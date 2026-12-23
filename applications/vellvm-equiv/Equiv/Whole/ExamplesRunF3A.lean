import Equiv.Whole.ExamplesRunF3Prelude

/-!
# `Equiv.Whole.ExamplesRunF3`, part A: array_gep, call_struct, loop_sum, oob_ub, partial_write, ptr_arg

Part of `Equiv.Whole.ExamplesRunF3` (`ExamplesRunF3.lean` has the overview and the `agree_` theorems), split into
`ExamplesRunF3Prelude`, `ExamplesRunF3A`, `ExamplesRunF3B` and `ExamplesRunF3` so that the two
halves elaborate in parallel. The declarations are moved verbatim and keep
their names in the namespace `Equiv.Whole.ExamplesRunF3`.
-/

namespace Equiv.Whole.ExamplesRunF3

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open Equiv.Whole.ExamplesRunF1 (agree_of_E1)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

attribute [local simp] t2d_I t2d_Pointer t2d_Function t2d_Void t2d_Array t2d_Struct t2d_Vector_I
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-! ## `data/p3d-programs/F3/array_gep.ll` -/

/-- The AST of `array_gep.ll`: `Equiv.Examples.P3dF3.F3_array_gepP` (one elaboration per program). -/
abbrev F3_array_gepP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_array_gepP
def F3_array_gepV : VProg := vellvm_prog% "data/p3d-programs/F3/array_gep.ll.v.ast"
def F3_array_gepM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/array_gep.ll"
/-- Vellvm's observation of `array_gep.ll` (as `Equiv.Examples.P3dF3.F3_array_gepObs`, the recorded run). -/
def F3_array_gepObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 33)))

theorem inF3_F3_array_gep : Equiv.Fragment.InF3 F3_array_gepP := by decide +kernel
theorem not_inF2fr_F3_array_gep : ¬ Equiv.Fragment.InF2fr F3_array_gepP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_array_gep : lower F3_array_gepP = F3_array_gepV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_array_gepP, Equiv.Examples.P3dF3.F3_array_gepP, F3_array_gepV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_array_gep : FileOk "array_gep.ll" := by unfold FileOk; decide +kernel

theorem start_F3_array_gep : startL F3_array_gepM "array_gep.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_array_gepM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_array_gep : Equiv.Whole.GlueF3.ArgcFileOk F3_array_gepM "array_gep.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_array_gepM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_array_gep : Equiv.Corr.scalarParamsD F3_array_gepP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_array_gep : ObsV (runV F3_array_gepP) F3_array_gepObs := by
  unfold runV F3_array_gepObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_array_gepP] []))) = F3_array_gepV from lower_F3_array_gep, F3_array_gepV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `array_gep.ll`'s Vellvm observation is not `i32 34`. -/
theorem not_obs_F3_array_gep_34 : ¬ ObsV (runV F3_array_gepP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 34)))) := by
  intro h
  have := ObsV.unique obs_F3_array_gep h
  unfold F3_array_gepObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `array_gep.ll` (`RunHypF3Agg.runHypF3_array_gep`, on the same AST). -/
theorem runHyp_F3_array_gep : Equiv.Whole.GlueF3.RunHypF3 F3_array_gepP :=
  Equiv.Whole.RunHypF3Agg.runHypF3_array_gep


/-! ## `data/p3d-programs/F3/call_struct.ll` -/

/-- The AST of `call_struct.ll`: `Equiv.Examples.P3dF3.F3_call_structP` (one elaboration per program). -/
abbrev F3_call_structP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_call_structP
def F3_call_structV : VProg := vellvm_prog% "data/p3d-programs/F3/call_struct.ll.v.ast"
def F3_call_structM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/call_struct.ll"
/-- Vellvm's observation of `call_struct.ll` (as `Equiv.Examples.P3dF3.F3_call_structObs`, the recorded run). -/
def F3_call_structObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 93)))

theorem inF3_F3_call_struct : Equiv.Fragment.InF3 F3_call_structP := by decide +kernel
theorem not_inF2fr_F3_call_struct : ¬ Equiv.Fragment.InF2fr F3_call_structP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_call_struct : lower F3_call_structP = F3_call_structV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F3_call_structP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "swap")) (callee_attrs F3_call_structP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F3_call_structP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F3_call_structP, Equiv.Examples.P3dF3.F3_call_structP, F3_call_structV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_call_struct : FileOk "call_struct.ll" := by unfold FileOk; decide +kernel

theorem start_F3_call_struct : startL F3_call_structM "call_struct.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_call_structM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_call_struct : Equiv.Whole.GlueF3.ArgcFileOk F3_call_structM "call_struct.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 1) (fn := F3_call_structM.funcs[1]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_call_struct : Equiv.Corr.scalarParamsD F3_call_structP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_call_struct : ObsV (runV F3_call_structP) F3_call_structObs := by
  unfold runV F3_call_structObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_call_structP] []))) = F3_call_structV from lower_F3_call_struct, F3_call_structV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `call_struct.ll`'s Vellvm observation is not `i32 94`. -/
theorem not_obs_F3_call_struct_94 : ¬ ObsV (runV F3_call_structP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 94)))) := by
  intro h
  have := ObsV.unique obs_F3_call_struct h
  unfold F3_call_structObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `call_struct.ll` (`RunHypF3CallWire.runHypF3_call_struct`, on the same AST). -/
theorem runHyp_F3_call_struct : Equiv.Whole.GlueF3.RunHypF3 F3_call_structP :=
  Equiv.Whole.RunHypF3CallWire.runHypF3_call_struct


/-! ## `data/p3d-programs/F3/loop_sum.ll` -/

/-- The AST of `loop_sum.ll`: `Equiv.Examples.P3dF3.F3_loop_sumP` (one elaboration per program). -/
abbrev F3_loop_sumP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_loop_sumP
def F3_loop_sumV : VProg := vellvm_prog% "data/p3d-programs/F3/loop_sum.ll.v.ast"
def F3_loop_sumM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/loop_sum.ll"
/-- Vellvm's observation of `loop_sum.ll` (as `Equiv.Examples.P3dF3.F3_loop_sumObs`, the recorded run). -/
def F3_loop_sumObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 10)))

theorem inF3_F3_loop_sum : Equiv.Fragment.InF3 F3_loop_sumP := by decide +kernel
theorem not_inF2fr_F3_loop_sum : ¬ Equiv.Fragment.InF2fr F3_loop_sumP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_loop_sum : lower F3_loop_sumP = F3_loop_sumV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_loop_sumP, Equiv.Examples.P3dF3.F3_loop_sumP, F3_loop_sumV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_loop_sum : FileOk "loop_sum.ll" := by unfold FileOk; decide +kernel

theorem start_F3_loop_sum : startL F3_loop_sumM "loop_sum.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_loop_sumM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_loop_sum : Equiv.Whole.GlueF3.ArgcFileOk F3_loop_sumM "loop_sum.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_loop_sumM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_loop_sum : Equiv.Corr.scalarParamsD F3_loop_sumP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_loop_sum : ObsV (runV F3_loop_sumP) F3_loop_sumObs := by
  unfold runV F3_loop_sumObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_loop_sumP] []))) = F3_loop_sumV from lower_F3_loop_sum, F3_loop_sumV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `loop_sum.ll`'s Vellvm observation is not `i32 11`. -/
theorem not_obs_F3_loop_sum_11 : ¬ ObsV (runV F3_loop_sumP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))) := by
  intro h
  have := ObsV.unique obs_F3_loop_sum h
  unfold F3_loop_sumObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `loop_sum.ll` (`RunHypF3Loop.runHypF3_loop_sum`, on the same AST). -/
theorem runHyp_F3_loop_sum : Equiv.Whole.GlueF3.RunHypF3 F3_loop_sumP :=
  Equiv.Whole.RunHypF3Loop.runHypF3_loop_sum


/-! ## `data/p3d-programs/F3/oob_ub.ll` -/

/-- The AST of `oob_ub.ll`: `Equiv.Examples.P3dF3.F3_oob_ubP` (one elaboration per program). -/
abbrev F3_oob_ubP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_oob_ubP
def F3_oob_ubV : VProg := vellvm_prog% "data/p3d-programs/F3/oob_ub.ll.v.ast"
def F3_oob_ubM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/oob_ub.ll"
/-- Vellvm's observation of `oob_ub.ll` (as `Equiv.Examples.P3dF3.F3_oob_ubObs`, the recorded run). -/
def F3_oob_ubObs : Obs dvalue := .fin {} .ub

theorem inF3_F3_oob_ub : Equiv.Fragment.InF3 F3_oob_ubP := by decide +kernel
theorem not_inF2fr_F3_oob_ub : ¬ Equiv.Fragment.InF2fr F3_oob_ubP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_oob_ub : lower F3_oob_ubP = F3_oob_ubV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_oob_ubP, Equiv.Examples.P3dF3.F3_oob_ubP, F3_oob_ubV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_oob_ub : FileOk "oob_ub.ll" := by unfold FileOk; decide +kernel

theorem start_F3_oob_ub : startL F3_oob_ubM "oob_ub.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_oob_ubM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_oob_ub : Equiv.Whole.GlueF3.ArgcFileOk F3_oob_ubM "oob_ub.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_oob_ubM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_oob_ub : Equiv.Corr.scalarParamsD F3_oob_ubP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_oob_ub : ObsV (runV F3_oob_ubP) F3_oob_ubObs := by
  unfold runV F3_oob_ubObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_oob_ubP] []))) = F3_oob_ubV from lower_F3_oob_ub, F3_oob_ubV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `oob_ub.ll` does not return `i32 0` in Vellvm (it is UB). -/
theorem not_obs_F3_oob_ub_ret0 : ¬ ObsV (runV F3_oob_ubP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_F3_oob_ub h
  unfold F3_oob_ubObs at this
  injection this with _ he
  cases he


/-! ## `data/p3d-programs/F3/partial_write.ll` -/

/-- The AST of `partial_write.ll`: `Equiv.Examples.P3dF3.F3_partial_writeP` (one elaboration per program). -/
abbrev F3_partial_writeP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_partial_writeP
def F3_partial_writeV : VProg := vellvm_prog% "data/p3d-programs/F3/partial_write.ll.v.ast"
def F3_partial_writeM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/partial_write.ll"
/-- Vellvm's observation of `partial_write.ll` (as `Equiv.Examples.P3dF3.F3_partial_writeObs`, the recorded run). -/
def F3_partial_writeObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 513)))

theorem inF3_F3_partial_write : Equiv.Fragment.InF3 F3_partial_writeP := by decide +kernel
theorem not_inF2fr_F3_partial_write : ¬ Equiv.Fragment.InF2fr F3_partial_writeP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_partial_write : lower F3_partial_writeP = F3_partial_writeV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_partial_writeP, Equiv.Examples.P3dF3.F3_partial_writeP, F3_partial_writeV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_partial_write : FileOk "partial_write.ll" := by unfold FileOk; decide +kernel

theorem start_F3_partial_write : startL F3_partial_writeM "partial_write.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_partial_writeM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_partial_write : Equiv.Whole.GlueF3.ArgcFileOk F3_partial_writeM "partial_write.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_partial_writeM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_partial_write : Equiv.Corr.scalarParamsD F3_partial_writeP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_partial_write : ObsV (runV F3_partial_writeP) F3_partial_writeObs := by
  unfold runV F3_partial_writeObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_partial_writeP] []))) = F3_partial_writeV from lower_F3_partial_write, F3_partial_writeV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `partial_write.ll`'s Vellvm observation is not `i32 514`. -/
theorem not_obs_F3_partial_write_514 : ¬ ObsV (runV F3_partial_writeP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 514)))) := by
  intro h
  have := ObsV.unique obs_F3_partial_write h
  unfold F3_partial_writeObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `partial_write.ll` (`RunHypF3Pairs.runHypF3_partial_write`, on the same AST). -/
theorem runHyp_F3_partial_write : Equiv.Whole.GlueF3.RunHypF3 F3_partial_writeP :=
  Equiv.Whole.RunHypF3Pairs.runHypF3_partial_write


/-! ## `data/p3d-programs/F3/ptr_arg.ll` -/

/-- The AST of `ptr_arg.ll`: `Equiv.Examples.P3dF3.F3_ptr_argP` (one elaboration per program). -/
abbrev F3_ptr_argP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_ptr_argP
def F3_ptr_argV : VProg := vellvm_prog% "data/p3d-programs/F3/ptr_arg.ll.v.ast"
def F3_ptr_argM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/ptr_arg.ll"
/-- Vellvm's observation of `ptr_arg.ll` (as `Equiv.Examples.P3dF3.F3_ptr_argObs`, the recorded run). -/
def F3_ptr_argObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 20)))

theorem inF3_F3_ptr_arg : Equiv.Fragment.InF3 F3_ptr_argP := by decide +kernel
theorem not_inF2fr_F3_ptr_arg : ¬ Equiv.Fragment.InF2fr F3_ptr_argP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_ptr_arg : lower F3_ptr_argP = F3_ptr_argV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "inc")) (callee_attrs F3_ptr_argP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F3_ptr_argP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F3_ptr_argP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F3_ptr_argP, Equiv.Examples.P3dF3.F3_ptr_argP, F3_ptr_argV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_ptr_arg : FileOk "ptr_arg.ll" := by unfold FileOk; decide +kernel

theorem start_F3_ptr_arg : startL F3_ptr_argM "ptr_arg.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_ptr_argM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_ptr_arg : Equiv.Whole.GlueF3.ArgcFileOk F3_ptr_argM "ptr_arg.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 1) (fn := F3_ptr_argM.funcs[1]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_ptr_arg : Equiv.Corr.scalarParamsD F3_ptr_argP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_ptr_arg : ObsV (runV F3_ptr_argP) F3_ptr_argObs := by
  unfold runV F3_ptr_argObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_ptr_argP] []))) = F3_ptr_argV from lower_F3_ptr_arg, F3_ptr_argV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `ptr_arg.ll`'s Vellvm observation is not `i32 21`. -/
theorem not_obs_F3_ptr_arg_21 : ¬ ObsV (runV F3_ptr_argP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 21)))) := by
  intro h
  have := ObsV.unique obs_F3_ptr_arg h
  unfold F3_ptr_argObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `ptr_arg.ll` (`RunHypF3CallWire.runHypF3_ptr_arg`, on the same AST). -/
theorem runHyp_F3_ptr_arg : Equiv.Whole.GlueF3.RunHypF3 F3_ptr_argP :=
  Equiv.Whole.RunHypF3CallWire.runHypF3_ptr_arg

end Equiv.Whole.ExamplesRunF3
