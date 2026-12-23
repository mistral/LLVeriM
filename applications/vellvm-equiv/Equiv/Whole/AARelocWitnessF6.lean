import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon
import Equiv.FragmentXMono

/-!
# NoRelocObs per-arm programs

Lean module encodings of the rule-6 programs for the per-arm list of the relocation route's
observation premise (`NoRelocObs`; the statement and its arms are
not in this file). For each program `X` this file proves only facts that
depend on existing definitions, in `F6Corpus`'s pattern: `inF6_X` (`X` is in F6),
`lower_X` (Vellvm's lowering), `corrP_X` (the two front ends agree, `CorrP`) and `start_X`
(`startL` picks `@main`). It states nothing about `NoRelocObs`.

Programs, by arm (differential-run evidence;
every one has a malloc at 8 mod 16 in Vellvm's run). That `AddrAdmissible`'s heap arm
fails is proved, in `AARelocWitnessF6Adm`, for `free0_q`, `free0_ctl`, `mut_puts`, `mut_slot_intload`
`heap_low4`, `exact` and `icmp_adj`; for `ptrpun`, `f6d_1117`, `f6d_1366`, `cascade` and
`exact_cascade` it is differential-run evidence only (the `heap` column and `first_miss`).
* free with relocated provenance at a Vellvm address that is not the block base:
  `free0_q` (mutation, Vellvm `i32 7` vs LLVM2Lean UB) and `free0_ctl` (control,
  `free` of the block start, both `i32 7`);
* `puts` of relocated pointer bytes: `mut_puts` (Vellvm prints `H`);
* integer load of relocated pointer bytes, no `ptrtoint`/`icmp` instruction: `mut_slot_intload`
  and `ptrpun` (reloc suite);
* `ptrtoint`: `f6d_1117` (V 180 / L 7 at the
  relocation oracle);
* pointer `icmp`: `f6d_1366` (`icmp uge` of a malloc against a later
  alloca, V 255 / L 254 at the relocation oracle);
* `ptrtoint` into `lshr exact`: `exact` (Vellvm UB "Branching on poison",
  LLVM2Lean ret 1 at the relocation oracle; the program never returns the address), with its control
  `exact_cascade` (the `lshr exact` reads a later alloca, not the malloc: UB on both sides at the
  relocation oracle);
* pointer `icmp eq` against another block's end: `icmp_adj` (reloc suite);
* positive control for relocation instead of replay: `cascade` (an
  unused malloc between two allocas, `ptrtoint b - ptrtoint a`: V 20, L 20 at the relocation oracle,
  36 at `oracleOf6`);
* `heap_low4` (`ptrtoint q & 15`; counter-case: LLVM2Lean returns 0 at
  every oracle, Vellvm 8), the case a premise about LLVM2Lean alone would accept.

`Equiv.lean` imports this file. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AARelocWitnessF6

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

/-! ## `fixtures/d0039-free0/free0_q.ll` -/

def free0_qP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-free0/free0_q.v.ast"
def free0_qV : VProg := vellvm_prog% "fixtures/d0039-free0/free0_q.v.ast"
def free0_qM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-free0/free0_q.ll"
theorem inF6_free0_q : Equiv.Fragment.InF6 free0_qP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_free0_q : lower free0_qP = free0_qV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs free0_qP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs free0_qP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs free0_qP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs free0_qP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, free0_qP, free0_qV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_free0_q : CorrP free0_qP free0_qM :=
  ⟨lower_free0_q ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_free0_q : startL free0_qM "free0_q.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := free0_qM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0039-free0/free0_ctl.ll` -/

def free0_ctlP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-free0/free0_ctl.v.ast"
def free0_ctlV : VProg := vellvm_prog% "fixtures/d0039-free0/free0_ctl.v.ast"
def free0_ctlM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-free0/free0_ctl.ll"
theorem inF6_free0_ctl : Equiv.Fragment.InF6 free0_ctlP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_free0_ctl : lower free0_ctlP = free0_ctlV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs free0_ctlP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs free0_ctlP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs free0_ctlP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs free0_ctlP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, free0_ctlP, free0_ctlV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_free0_ctl : CorrP free0_ctlP free0_ctlM :=
  ⟨lower_free0_ctl ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_free0_ctl : startL free0_ctlM "free0_ctl.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := free0_ctlM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `docs/hypotheses/aa-oracle-indep/mut_puts.ll` -/

def mut_putsP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-oracle-indep/mut_puts.v.ast"
def mut_putsV : VProg := vellvm_prog% "docs/hypotheses/aa-oracle-indep/mut_puts.v.ast"
def mut_putsM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-oracle-indep/mut_puts.ll"
theorem inF6_mut_puts : Equiv.Fragment.InF6 mut_putsP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_mut_puts : lower mut_putsP = mut_putsV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs mut_putsP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs mut_putsP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs mut_putsP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs mut_putsP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, mut_putsP, mut_putsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_mut_puts : CorrP mut_putsP mut_putsM :=
  ⟨lower_mut_puts ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_mut_puts : startL mut_putsM "mut_puts.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := mut_putsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `docs/hypotheses/aa-oracle-indep/mut_slot_intload.ll` -/

def mut_slot_intloadP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-oracle-indep/mut_slot_intload.v.ast"
def mut_slot_intloadV : VProg := vellvm_prog% "docs/hypotheses/aa-oracle-indep/mut_slot_intload.v.ast"
def mut_slot_intloadM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-oracle-indep/mut_slot_intload.ll"
theorem inF6_mut_slot_intload : Equiv.Fragment.InF6 mut_slot_intloadP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_mut_slot_intload : lower mut_slot_intloadP = mut_slot_intloadV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs mut_slot_intloadP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs mut_slot_intloadP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs mut_slot_intloadP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs mut_slot_intloadP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, mut_slot_intloadP, mut_slot_intloadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_mut_slot_intload : CorrP mut_slot_intloadP mut_slot_intloadM :=
  ⟨lower_mut_slot_intload ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_mut_slot_intload : startL mut_slot_intloadM "mut_slot_intload.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := mut_slot_intloadM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0039-reloc-suite/ptrpun.ll` -/

def ptrpunP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-reloc-suite/ptrpun.v.ast"
def ptrpunV : VProg := vellvm_prog% "fixtures/d0039-reloc-suite/ptrpun.v.ast"
def ptrpunM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-reloc-suite/ptrpun.ll"
theorem inF6_ptrpun : Equiv.Fragment.InF6 ptrpunP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_ptrpun : lower ptrpunP = ptrpunV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs ptrpunP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs ptrpunP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs ptrpunP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, ptrpunP, ptrpunV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_ptrpun : CorrP ptrpunP ptrpunM :=
  ⟨lower_ptrpun ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_ptrpun : startL ptrpunM "ptrpun.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := ptrpunM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `docs/hypotheses/aa-oracle-indep/F6d-1117.ll` -/

def f6d_1117P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-oracle-indep/F6d-1117.v.ast"
def f6d_1117V : VProg := vellvm_prog% "docs/hypotheses/aa-oracle-indep/F6d-1117.v.ast"
def f6d_1117M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-oracle-indep/F6d-1117.ll"
theorem inF6_f6d_1117 : Equiv.Fragment.InF6 f6d_1117P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_f6d_1117 : lower f6d_1117P = f6d_1117V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs f6d_1117P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs f6d_1117P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs f6d_1117P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, f6d_1117P, f6d_1117V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_f6d_1117 : CorrP f6d_1117P f6d_1117M :=
  ⟨lower_f6d_1117 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_f6d_1117 : startL f6d_1117M "F6d-1117.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := f6d_1117M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `docs/hypotheses/aa-oracle-indep/F6d-1366.ll` -/

def f6d_1366P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-oracle-indep/F6d-1366.v.ast"
def f6d_1366V : VProg := vellvm_prog% "docs/hypotheses/aa-oracle-indep/F6d-1366.v.ast"
def f6d_1366M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-oracle-indep/F6d-1366.ll"
theorem inF6_f6d_1366 : Equiv.Fragment.InF6 f6d_1366P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_f6d_1366 : lower f6d_1366P = f6d_1366V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs f6d_1366P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs f6d_1366P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs f6d_1366P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, f6d_1366P, f6d_1366V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_f6d_1366 : CorrP f6d_1366P f6d_1366M :=
  ⟨lower_f6d_1366 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_f6d_1366 : startL f6d_1366M "F6d-1366.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := f6d_1366M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0039/heap_low4.ll` -/

def heap_low4P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039/heap_low4.v.ast"
def heap_low4V : VProg := vellvm_prog% "fixtures/d0039/heap_low4.v.ast"
def heap_low4M : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039/heap_low4.ll"
theorem inF6_heap_low4 : Equiv.Fragment.InF6 heap_low4P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_heap_low4 : lower heap_low4P = heap_low4V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs heap_low4P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs heap_low4P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs heap_low4P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, heap_low4P, heap_low4V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_heap_low4 : CorrP heap_low4P heap_low4M :=
  ⟨lower_heap_low4 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_heap_low4 : startL heap_low4M "heap_low4.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := heap_low4M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)


/-! ## `fixtures/d0039-exact/exact.ll` -/

def exactP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-exact/exact.v.ast"
def exactV : VProg := vellvm_prog% "fixtures/d0039-exact/exact.v.ast"
def exactM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-exact/exact.ll"
theorem inF6_exact : Equiv.Fragment.InF6 exactP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_exact : lower exactP = exactV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs exactP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs exactP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs exactP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, exactP, exactV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_exact : CorrP exactP exactM :=
  ⟨lower_exact ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_exact : startL exactM "exact.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := exactM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0039-reloc-suite/icmp_adj.ll` -/

def icmp_adjP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-reloc-suite/icmp_adj.v.ast"
def icmp_adjV : VProg := vellvm_prog% "fixtures/d0039-reloc-suite/icmp_adj.v.ast"
def icmp_adjM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-reloc-suite/icmp_adj.ll"
theorem inF6_icmp_adj : Equiv.Fragment.InF6 icmp_adjP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_icmp_adj : lower icmp_adjP = icmp_adjV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs icmp_adjP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs icmp_adjP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs icmp_adjP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, icmp_adjP, icmp_adjV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_icmp_adj : CorrP icmp_adjP icmp_adjM :=
  ⟨lower_icmp_adj ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_icmp_adj : startL icmp_adjM "icmp_adj.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := icmp_adjM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0039-cascade/cascade.ll` -/

def cascadeP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-cascade/cascade.v.ast"
def cascadeV : VProg := vellvm_prog% "fixtures/d0039-cascade/cascade.v.ast"
def cascadeM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-cascade/cascade.ll"
theorem inF6_cascade : Equiv.Fragment.InF6 cascadeP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_cascade : lower cascadeP = cascadeV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs cascadeP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs cascadeP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs cascadeP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, cascadeP, cascadeV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_cascade : CorrP cascadeP cascadeM :=
  ⟨lower_cascade ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_cascade : startL cascadeM "cascade.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := cascadeM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)


/-! ## `fixtures/d0039-exact/exact_cascade.ll` -/

def exact_cascadeP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-exact/exact_cascade.v.ast"
def exact_cascadeV : VProg := vellvm_prog% "fixtures/d0039-exact/exact_cascade.v.ast"
def exact_cascadeM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-exact/exact_cascade.ll"
theorem inF6_exact_cascade : Equiv.Fragment.InF6 exact_cascadeP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_exact_cascade : lower exact_cascadeP = exact_cascadeV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs exact_cascadeP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs exact_cascadeP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs exact_cascadeP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, exact_cascadeP, exact_cascadeV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_exact_cascade : CorrP exact_cascadeP exact_cascadeM :=
  ⟨lower_exact_cascade ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_exact_cascade : startL exact_cascadeM "exact_cascade.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := exact_cascadeM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)


end Equiv.Whole.AARelocWitnessF6
