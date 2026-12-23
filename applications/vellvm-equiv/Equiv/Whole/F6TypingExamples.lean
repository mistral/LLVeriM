import Equiv.Whole.F6Typing
import Equiv.Whole.F6CoverageCex
import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6: `TyOkD` on six programs

`TyOkD` is decided by the kernel on the lowered program (`lower_X`, then `decide +kernel`; `lower`
itself goes through `typ_to_dtyp`, which the kernel does not unfold).

* Instance: `callchain.ll` (`CorrP` by `corrP_callchain`) passes it.
* Instance: `data/f6-cov/main_selfcall.ll`, an `i32 ()` `@main` that calls itself,
  passes it: its call passes no argument, and `mainParamTys` reads `@main`'s parameters from its
  arity (with `@main` pinned to `i32, ptr`, `callTyOk` failed here).
* Instance: `data/f6-cov/dead_illtyped.ll` (`CorrP` to its `@main` without the dead
  block, `F6TypingDeadCex.corrP_dead`) passes it: its unreachable block `%dead` uses
  the `ptr` local `%p` at `i64`, and `TyOkD` checks only reachable blocks (`reachB`). Against the
  first `TyOkD`, over all blocks, this program refuted `tyOk_of_corrP_stmt`.
* Mutations: `F6CoverageCex.storeIllTypedP` and `unnamedIcmpP`, absent from LLVM, fail it:
  the `ptr` local `%q` (a `getelementptr`) is stored, or compared, at `i64`. So `TyOkD` is the fact
  `CorrP` adds to `f4?`/`f5?` for clauses 2 and 4a (`tyOk_of_corrP_stmt`).
* φ edges: `data/f6-cov/phi_illtyped.ll` (mutation) takes the `ptr`
  local `%p` at `i64` in a φ on the reachable edge `entry → b`, and `phiEdgesOk` rejects it
  (`not_tyOk_phiIll`). `data/f6-cov/phi_dupid.ll` (instance, duplicate-id shape) has the
  same ill-typed entry for source `%a` of a reachable φ, but only a second, unreachable `%a` jumps
  there; `findBlock` picks the first `%a`, so the edge-wise check does not read it and `TyOkD` holds
  (`tyOk_phiDup`), where a per-source-id check would reject it.
-/

namespace Equiv.Whole.F6TypingExamples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
  Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Whole.F6Typing
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- **Instance**: `callchain.ll` is typed. -/
theorem tyOk_callchain : TyOkD (lower ExamplesRunF1.callchainP) = true := by
  rw [ExamplesRunF1.lower_callchain]; decide +kernel

def storeIllTypedV : VProg := vellvm_prog% "data/f6-cov/store_illtyped.ll.v.ast"

set_option maxRecDepth 10000 in
theorem lower_storeIllTyped : lower F6CoverageCex.storeIllTypedP = storeIllTypedV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F6CoverageCex.storeIllTypedP, storeIllTypedV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

set_option maxRecDepth 100000 in
/-- **Mutation**: `store_illtyped.ll` stores the `ptr` local `%q` at `i64`. -/
theorem not_tyOk_storeIllTyped : TyOkD (lower F6CoverageCex.storeIllTypedP) = false := by
  rw [lower_storeIllTyped]; decide +kernel

def unnamedIcmpV : VProg := vellvm_prog% "data/f6-cov/unnamed_icmp.ll.v.ast"

set_option maxRecDepth 10000 in
theorem lower_unnamedIcmp : lower F6CoverageCex.unnamedIcmpP = unnamedIcmpV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F6CoverageCex.unnamedIcmpP, unnamedIcmpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

set_option maxRecDepth 100000 in
/-- **Mutation**: `unnamed_icmp.ll` compares the `ptr` local `%q` at `i64`. -/
theorem not_tyOk_unnamedIcmp : TyOkD (lower F6CoverageCex.unnamedIcmpP) = false := by
  rw [lower_unnamedIcmp]; decide +kernel

def mainSelfcallP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/main_selfcall.ll.v.ast"
def mainSelfcallV : VProg := vellvm_prog% "data/f6-cov/main_selfcall.ll.v.ast"

theorem inF4_mainSelfcall : Equiv.Fragment.InF4 mainSelfcallP := by decide +kernel
theorem inF5_mainSelfcall : Equiv.Fragment.InF5 mainSelfcallP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_mainSelfcall : lower mainSelfcallP = mainSelfcallV := by
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs mainSelfcallP) =
      some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs mainSelfcallP = C at h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h2
  simp [h2, mainSelfcallP, mainSelfcallV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

set_option maxRecDepth 100000 in
/-- **Instance**: an `i32 ()` `@main` calling itself is typed; `@main`'s parameter
types are `[]`, its arity's. -/
theorem tyOk_mainSelfcall : TyOkD (lower mainSelfcallP) = true := by
  rw [lower_mainSelfcall]; decide +kernel

set_option maxRecDepth 100000 in
/-- The self-call's argument list is `[]`, and so is `paramTys` at `@main`. -/
theorem paramTys_mainSelfcall :
    paramTys (lower mainSelfcallP) (Name (string% "main")) = [] := by
  rw [lower_mainSelfcall]; decide +kernel

def deadP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/dead_illtyped.ll.v.ast"
def deadV : VProg := vellvm_prog% "data/f6-cov/dead_illtyped.ll.v.ast"

theorem inF4_dead : Equiv.Fragment.InF4 deadP := by decide +kernel
theorem inF5_dead : Equiv.Fragment.InF5 deadP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_dead : lower deadP = deadV := by
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs deadP) =
      some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs deadP = C at h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h2
  simp [h2, deadP, deadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

set_option maxRecDepth 100000 in
/-- **Instance** (refutation of the first `TyOkD`, `F6TypingDeadCex`): the
unreachable block `%dead` of `dead_illtyped.ll` uses the `ptr` local `%p` at `i64`; `TyOkD` checks
reachable blocks only, so it holds. -/
theorem tyOk_dead : TyOkD (lower deadP) = true := by
  rw [lower_dead]; decide +kernel

set_option maxRecDepth 100000 in
/-- `%dead` is not reachable: `reachB` of `@main` is its entry block alone. -/
theorem reachB_dead : (deadV.m_definitions.map fun d => (reachB (df_instrs d)).length) = [1] := by
  decide +kernel

def phiIllP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/phi_illtyped.ll.v.ast"
def phiIllV : VProg := vellvm_prog% "data/f6-cov/phi_illtyped.ll.v.ast"

theorem inF4_phiIll : Equiv.Fragment.InF4 phiIllP := by decide +kernel
theorem inF5_phiIll : Equiv.Fragment.InF5 phiIllP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_phiIll : lower phiIllP = phiIllV := by
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs phiIllP) =
      some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs phiIllP = C at h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h2
  simp [h2, phiIllP, phiIllV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

set_option maxRecDepth 100000 in
/-- **Mutation**: `phi_illtyped.ll`'s φ takes the `ptr` local `%p` at
`i64` on the reachable edge `entry → b`; the edge-wise φ check `phiEdgesOk` rejects it, so `TyOkD`
fails. -/
theorem not_tyOk_phiIll : TyOkD (lower phiIllP) = false := by
  rw [lower_phiIll]; decide +kernel

def phiDupP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/phi_dupid.ll.v.ast"
def phiDupV : VProg := vellvm_prog% "data/f6-cov/phi_dupid.ll.v.ast"

theorem inF4_phiDup : Equiv.Fragment.InF4 phiDupP := by decide +kernel
theorem inF5_phiDup : Equiv.Fragment.InF5 phiDupP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_phiDup : lower phiDupP = phiDupV := by
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs phiDupP) =
      some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs phiDupP = C at h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h2
  simp [h2, phiDupP, phiDupV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

set_option maxRecDepth 100000 in
/-- **Instance** (duplicate-id shape): in `phi_dupid.ll` the ill-typed φ
entry of the reachable `%t` comes from source `%a`, but only the second, unreachable `%a` jumps to
`%t`; `findBlock` picks the first `%a`, which returns. The edge-wise `phiEdgesOk` does not read the
entry, so `TyOkD` holds; a per-source-id check would reject it. -/
theorem tyOk_phiDup : TyOkD (lower phiDupP) = true := by
  rw [lower_phiDup]; decide +kernel

/-- **Mutation**: a boolean literal at an aggregate type is rejected.
Vellvm gives `true`/`false` the value `DVALUE_I 1` at every type, which does not fit `{i1}`. `CorrP`
relates `EXP_Bool` only at `i1` (`ConstRel.bool`), so no corpus program has this operand. -/
theorem not_opTyOk_boolStruct :
    opTyOk [] (DTYPE_Struct false [DTYPE_I 1], EXP_Bool true) = false := by decide +kernel

/-- Control: the same literal at `i1` passes. -/
theorem opTyOk_bool_i1 : opTyOk [] (DTYPE_I 1, EXP_Bool true) = true := by decide +kernel

end Equiv.Whole.F6TypingExamples
