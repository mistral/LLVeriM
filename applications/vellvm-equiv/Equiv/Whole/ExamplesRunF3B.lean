import Equiv.Whole.ExamplesRunF3Prelude

/-!
# `Equiv.Whole.ExamplesRunF3`, part B: pun, store_load, struct_field, struct_roundtrip, uninit_load, vec_mem, flags23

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

/-! ## `data/p3d-programs/F3/pun.ll` -/

/-- The AST of `pun.ll`: `Equiv.Examples.P3dF3.F3_punP` (one elaboration per program). -/
abbrev F3_punP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_punP
def F3_punV : VProg := vellvm_prog% "data/p3d-programs/F3/pun.ll.v.ast"
def F3_punM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/pun.ll"
/-- Vellvm's observation of `pun.ll` (as `Equiv.Examples.P3dF3.F3_punObs`, the recorded run). -/
def F3_punObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 86)))

theorem inF3_F3_pun : Equiv.Fragment.InF3 F3_punP := by decide +kernel
theorem not_inF2fr_F3_pun : ¬ Equiv.Fragment.InF2fr F3_punP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_pun : lower F3_punP = F3_punV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_punP, Equiv.Examples.P3dF3.F3_punP, F3_punV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_pun : FileOk "pun.ll" := by unfold FileOk; decide +kernel

theorem start_F3_pun : startL F3_punM "pun.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_punM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_pun : Equiv.Whole.GlueF3.ArgcFileOk F3_punM "pun.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_punM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_pun : Equiv.Corr.scalarParamsD F3_punP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_pun : ObsV (runV F3_punP) F3_punObs := by
  unfold runV F3_punObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_punP] []))) = F3_punV from lower_F3_pun, F3_punV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `pun.ll`'s Vellvm observation is not `i32 87`. -/
theorem not_obs_F3_pun_87 : ¬ ObsV (runV F3_punP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 87)))) := by
  intro h
  have := ObsV.unique obs_F3_pun h
  unfold F3_punObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `pun.ll` (`RunHypF3Pairs.runHypF3_pun`, on the same AST). -/
theorem runHyp_F3_pun : Equiv.Whole.GlueF3.RunHypF3 F3_punP :=
  Equiv.Whole.RunHypF3Pairs.runHypF3_pun


/-! ## `data/p3d-programs/F3/store_load.ll` -/

/-- The AST of `store_load.ll`: `Equiv.Examples.P3dF3.F3_store_loadP` (one elaboration per program). -/
abbrev F3_store_loadP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_store_loadP
def F3_store_loadV : VProg := vellvm_prog% "data/p3d-programs/F3/store_load.ll.v.ast"
def F3_store_loadM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/store_load.ll"
/-- Vellvm's observation of `store_load.ll` (as `Equiv.Examples.P3dF3.F3_store_loadObs`, the recorded run). -/
def F3_store_loadObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))

theorem inF3_F3_store_load : Equiv.Fragment.InF3 F3_store_loadP := by decide +kernel
theorem not_inF2fr_F3_store_load : ¬ Equiv.Fragment.InF2fr F3_store_loadP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_store_load : lower F3_store_loadP = F3_store_loadV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_store_loadP, Equiv.Examples.P3dF3.F3_store_loadP, F3_store_loadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_store_load : FileOk "store_load.ll" := by unfold FileOk; decide +kernel

theorem start_F3_store_load : startL F3_store_loadM "store_load.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_store_loadM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_store_load : Equiv.Whole.GlueF3.ArgcFileOk F3_store_loadM "store_load.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_store_loadM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_store_load : Equiv.Corr.scalarParamsD F3_store_loadP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_store_load : ObsV (runV F3_store_loadP) F3_store_loadObs := by
  unfold runV F3_store_loadObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_store_loadP] []))) = F3_store_loadV from lower_F3_store_load, F3_store_loadV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `store_load.ll`'s Vellvm observation is not `i32 43`. -/
theorem not_obs_F3_store_load_43 : ¬ ObsV (runV F3_store_loadP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 43)))) := by
  intro h
  have := ObsV.unique obs_F3_store_load h
  unfold F3_store_loadObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `store_load.ll` (`RunHypF3Pairs.runHypF3_store_load`, on the same AST). -/
theorem runHyp_F3_store_load : Equiv.Whole.GlueF3.RunHypF3 F3_store_loadP :=
  Equiv.Whole.RunHypF3Pairs.runHypF3_store_load


/-! ## `data/p3d-programs/F3/struct_field.ll` -/

/-- The AST of `struct_field.ll`: `Equiv.Examples.P3dF3.F3_struct_fieldP` (one elaboration per program). -/
abbrev F3_struct_fieldP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_struct_fieldP
def F3_struct_fieldV : VProg := vellvm_prog% "data/p3d-programs/F3/struct_field.ll.v.ast"
def F3_struct_fieldM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/struct_field.ll"
/-- Vellvm's observation of `struct_field.ll` (as `Equiv.Examples.P3dF3.F3_struct_fieldObs`, the recorded run). -/
def F3_struct_fieldObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))

theorem inF3_F3_struct_field : Equiv.Fragment.InF3 F3_struct_fieldP := by decide +kernel
theorem not_inF2fr_F3_struct_field : ¬ Equiv.Fragment.InF2fr F3_struct_fieldP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_struct_field : lower F3_struct_fieldP = F3_struct_fieldV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_struct_fieldP, Equiv.Examples.P3dF3.F3_struct_fieldP, F3_struct_fieldV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_struct_field : FileOk "struct_field.ll" := by unfold FileOk; decide +kernel

theorem start_F3_struct_field : startL F3_struct_fieldM "struct_field.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_struct_fieldM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_struct_field : Equiv.Whole.GlueF3.ArgcFileOk F3_struct_fieldM "struct_field.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_struct_fieldM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_struct_field : Equiv.Corr.scalarParamsD F3_struct_fieldP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_struct_field : ObsV (runV F3_struct_fieldP) F3_struct_fieldObs := by
  unfold runV F3_struct_fieldObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_struct_fieldP] []))) = F3_struct_fieldV from lower_F3_struct_field, F3_struct_fieldV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `struct_field.ll`'s Vellvm observation is not `i32 6`. -/
theorem not_obs_F3_struct_field_6 : ¬ ObsV (runV F3_struct_fieldP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 6)))) := by
  intro h
  have := ObsV.unique obs_F3_struct_field h
  unfold F3_struct_fieldObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `struct_field.ll` (`RunHypF3Agg.runHypF3_struct_field`, on the same AST). -/
theorem runHyp_F3_struct_field : Equiv.Whole.GlueF3.RunHypF3 F3_struct_fieldP :=
  Equiv.Whole.RunHypF3Agg.runHypF3_struct_field


/-! ## `data/p3d-programs/F3/struct_roundtrip.ll` -/

/-- The AST of `struct_roundtrip.ll`: `Equiv.Examples.P3dF3.F3_struct_roundtripP` (one elaboration per program). -/
abbrev F3_struct_roundtripP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_struct_roundtripP
def F3_struct_roundtripV : VProg := vellvm_prog% "data/p3d-programs/F3/struct_roundtrip.ll.v.ast"
def F3_struct_roundtripM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/struct_roundtrip.ll"
/-- Vellvm's observation of `struct_roundtrip.ll` (as `Equiv.Examples.P3dF3.F3_struct_roundtripObs`, the recorded run). -/
def F3_struct_roundtripObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))

theorem inF3_F3_struct_roundtrip : Equiv.Fragment.InF3 F3_struct_roundtripP := by decide +kernel
theorem not_inF2fr_F3_struct_roundtrip : ¬ Equiv.Fragment.InF2fr F3_struct_roundtripP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_struct_roundtrip : lower F3_struct_roundtripP = F3_struct_roundtripV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_struct_roundtripP, Equiv.Examples.P3dF3.F3_struct_roundtripP, F3_struct_roundtripV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_struct_roundtrip : FileOk "struct_roundtrip.ll" := by unfold FileOk; decide +kernel

theorem start_F3_struct_roundtrip : startL F3_struct_roundtripM "struct_roundtrip.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_struct_roundtripM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_struct_roundtrip : Equiv.Whole.GlueF3.ArgcFileOk F3_struct_roundtripM "struct_roundtrip.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_struct_roundtripM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_struct_roundtrip : Equiv.Corr.scalarParamsD F3_struct_roundtripP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_struct_roundtrip : ObsV (runV F3_struct_roundtripP) F3_struct_roundtripObs := by
  unfold runV F3_struct_roundtripObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_struct_roundtripP] []))) = F3_struct_roundtripV from lower_F3_struct_roundtrip, F3_struct_roundtripV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `struct_roundtrip.ll`'s Vellvm observation is not `i32 43`. -/
theorem not_obs_F3_struct_roundtrip_43 : ¬ ObsV (runV F3_struct_roundtripP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 43)))) := by
  intro h
  have := ObsV.unique obs_F3_struct_roundtrip h
  unfold F3_struct_roundtripObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `struct_roundtrip.ll` (`RunHypF3Agg.runHypF3_struct_roundtrip`, on the same AST). -/
theorem runHyp_F3_struct_roundtrip : Equiv.Whole.GlueF3.RunHypF3 F3_struct_roundtripP :=
  Equiv.Whole.RunHypF3Agg.runHypF3_struct_roundtrip


/-! ## `data/p3d-programs/F3/uninit_load.ll` -/

/-- The AST of `uninit_load.ll`: `Equiv.Examples.P3dF3.F3_uninit_loadP` (one elaboration per program). -/
abbrev F3_uninit_loadP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_uninit_loadP
def F3_uninit_loadV : VProg := vellvm_prog% "data/p3d-programs/F3/uninit_load.ll.v.ast"
def F3_uninit_loadM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/uninit_load.ll"
/-- Vellvm's observation of `uninit_load.ll` (as `Equiv.Examples.P3dF3.F3_uninit_loadObs`, the recorded run). -/
def F3_uninit_loadObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF3fr_F3_uninit_load : Equiv.Fragment.InF3fr F3_uninit_loadP := by decide +kernel
theorem not_inF3_F3_uninit_load : ¬ Equiv.Fragment.InF3 F3_uninit_loadP := by decide +kernel
theorem not_inF2fr_F3_uninit_load : ¬ Equiv.Fragment.InF2fr F3_uninit_loadP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_uninit_load : lower F3_uninit_loadP = F3_uninit_loadV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_uninit_loadP, Equiv.Examples.P3dF3.F3_uninit_loadP, F3_uninit_loadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_uninit_load : FileOk "uninit_load.ll" := by unfold FileOk; decide +kernel

theorem start_F3_uninit_load : startL F3_uninit_loadM "uninit_load.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_uninit_loadM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_uninit_load : Equiv.Whole.GlueF3.ArgcFileOk F3_uninit_loadM "uninit_load.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_uninit_loadM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_uninit_load : ObsV (runV F3_uninit_loadP) F3_uninit_loadObs := by
  unfold runV F3_uninit_loadObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_uninit_loadP] []))) = F3_uninit_loadV from lower_F3_uninit_load, F3_uninit_loadV, vagg,
    Vellvm.Semantics.Handlers.Draw.handle_draw, Equiv.Sim.VFreeze.denote_freeze_poison,
    Vellvm.Semantics.InterpretationStack.fused_draw, Vellvm.Semantics.LLVMEvents.EOU_to_itree,
    Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i,
    Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
    Vellvm.Semantics.Operations.Freeze.freeze_base, Vellvm.Semantics.LLVMEvents.draw]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `uninit_load.ll`'s Vellvm observation is not `i32 1`. -/
theorem not_obs_F3_uninit_load_1 : ¬ ObsV (runV F3_uninit_loadP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  intro h
  have := ObsV.unique obs_F3_uninit_load h
  unfold F3_uninit_loadObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_uninit_load : Equiv.Corr.scalarParamsD F3_uninit_loadP = true := by
  decide +kernel

/-- `RunHypF3fr` on `uninit_load.ll` (`RunHypF3Uninit.runHypF3fr_uninit_load`, on the same AST). -/
theorem runHyp_F3_uninit_load : Equiv.Whole.RunHypF3fr.RunHypF3fr F3_uninit_loadP :=
  Equiv.Whole.RunHypF3Uninit.runHypF3fr_uninit_load


/-! ## `data/p3d-programs/F3/vec_mem.ll` -/

/-- The AST of `vec_mem.ll`: `Equiv.Examples.P3dF3.F3_vec_memP` (one elaboration per program). -/
abbrev F3_vec_memP : Equiv.Fragment.Prog := Equiv.Examples.P3dF3.F3_vec_memP
def F3_vec_memV : VProg := vellvm_prog% "data/p3d-programs/F3/vec_mem.ll.v.ast"
def F3_vec_memM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/vec_mem.ll"
/-- Vellvm's observation of `vec_mem.ll` (as `Equiv.Examples.P3dF3.F3_vec_memObs`, the recorded run). -/
def F3_vec_memObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))

theorem inF3_F3_vec_mem : Equiv.Fragment.InF3 F3_vec_memP := by decide +kernel
theorem not_inF2fr_F3_vec_mem : ¬ Equiv.Fragment.InF2fr F3_vec_memP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F3_vec_mem : lower F3_vec_memP = F3_vec_memV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_vec_memP, Equiv.Examples.P3dF3.F3_vec_memP, F3_vec_memV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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

theorem fileOk_F3_vec_mem : FileOk "vec_mem.ll" := by unfold FileOk; decide +kernel

theorem start_F3_vec_mem : startL F3_vec_memM "vec_mem.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F3_vec_memM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_F3_vec_mem : Equiv.Whole.GlueF3.ArgcFileOk F3_vec_memM "vec_mem.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := F3_vec_memM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_F3_vec_mem : Equiv.Corr.scalarParamsD F3_vec_memP = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F3_vec_mem : ObsV (runV F3_vec_memP) F3_vec_memObs := by
  unfold runV F3_vec_memObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F3_vec_memP] []))) = F3_vec_memV from lower_F3_vec_mem, F3_vec_memV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `vec_mem.ll`'s Vellvm observation is not `i32 9`. -/
theorem not_obs_F3_vec_mem_9 : ¬ ObsV (runV F3_vec_memP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 9)))) := by
  intro h
  have := ObsV.unique obs_F3_vec_mem h
  unfold F3_vec_memObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `vec_mem.ll` (`RunHypF3Agg.runHypF3_vec_mem`, on the same AST). -/
theorem runHyp_F3_vec_mem : Equiv.Whole.GlueF3.RunHypF3 F3_vec_memP :=
  Equiv.Whole.RunHypF3Agg.runHypF3_vec_mem


/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll` -/

def s0_fidelity_flags23P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll.v.ast"
def s0_fidelity_flags23V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll.v.ast"
def s0_fidelity_flags23M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll"
/-- Vellvm's observation of `flags23.ll` (as `Equiv.Examples.P3dF3.s0_fidelity_flags23Obs`, the recorded run). -/
def s0_fidelity_flags23Obs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))

theorem inF3_s0_fidelity_flags23 : Equiv.Fragment.InF3 s0_fidelity_flags23P := by decide +kernel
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

theorem fileOk_s0_fidelity_flags23 : FileOk "flags23.ll" := by unfold FileOk; decide +kernel

theorem start_s0_fidelity_flags23 : startL s0_fidelity_flags23M "flags23.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_fidelity_flags23M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_s0_fidelity_flags23 : Equiv.Whole.GlueF3.ArgcFileOk s0_fidelity_flags23M "flags23.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := s0_fidelity_flags23M.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `scalarParamsD`: non-main parameters are integers or pointers. -/
theorem scalarParams_s0_fidelity_flags23 : Equiv.Corr.scalarParamsD s0_fidelity_flags23P = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_fidelity_flags23 : ObsV (runV s0_fidelity_flags23P) s0_fidelity_flags23Obs := by
  unfold runV s0_fidelity_flags23Obs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_fidelity_flags23P] []))) = s0_fidelity_flags23V from lower_s0_fidelity_flags23, s0_fidelity_flags23V, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `flags23.ll`'s Vellvm observation is not `i32 12`. -/
theorem not_obs_s0_fidelity_flags23_12 : ¬ ObsV (runV s0_fidelity_flags23P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 12)))) := by
  intro h
  have := ObsV.unique obs_s0_fidelity_flags23 h
  unfold s0_fidelity_flags23Obs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- `RunHypF3` on `flags23.ll` (`RunHypF3Flags23.runHypF3_flags23`, on the same AST). -/
theorem runHyp_s0_fidelity_flags23 : Equiv.Whole.GlueF3.RunHypF3 s0_fidelity_flags23P :=
  Equiv.Whole.RunHypF3Flags23.runHypF3_flags23

end Equiv.Whole.ExamplesRunF3
