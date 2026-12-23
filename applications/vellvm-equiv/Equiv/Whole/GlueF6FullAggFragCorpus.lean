import Equiv.Whole.F6CorpusRun

/-!
# `agg_fragbits.ll`: corpus facts (D-0059 witness)

`agg_fragbits.ll` loads
`{ptr}` over `%x`'s first 4 pointer bytes plus 4 zero bytes. Vellvm returns `i32 0`; LLVM2Lean refuses
the load (`Mem.addrRead`) at every oracle. This file holds the program-level facts that the
`¬E3` half (`GlueF6FullAggFrag`) and the `¬NoPtrMix` reach (`GlueF6FullAggFragReach`) share:
`InF6`, `lower`, `CorrP`, `startL`, and Vellvm's observation `ret 0`.
-/

namespace Equiv.Whole.GlueF6FullAggFrag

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

set_option linter.unusedSimpArgs false
open Equiv.Whole.F6Corpus (m2d_ptr)

/-! ## `docs/hypotheses/ptrmix-witness-fd07/agg_fragbits.ll` -/

def agg_fragbitsP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ptrmix-witness-fd07/agg_fragbits.v.ast"
def agg_fragbitsV : VProg := vellvm_prog% "docs/hypotheses/ptrmix-witness-fd07/agg_fragbits.v.ast"
def agg_fragbitsM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ptrmix-witness-fd07/agg_fragbits.ll"
theorem inF6_agg_fragbits : Equiv.Fragment.InF6 agg_fragbitsP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_agg_fragbits : lower agg_fragbitsP = agg_fragbitsV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [agg_fragbitsP, agg_fragbitsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_agg_fragbits : CorrP agg_fragbitsP agg_fragbitsM :=
  ⟨lower_agg_fragbits ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_agg_fragbits : startL agg_fragbitsM "agg_fragbits.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := agg_fragbitsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)


def agg_fragbitsObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_agg_fragbits : ObsV (runV agg_fragbitsP) agg_fragbitsObs := by
  unfold runV agg_fragbitsObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [agg_fragbitsP] []))) = agg_fragbitsV from lower_agg_fragbits, agg_fragbitsV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [agg_fragbitsP] []))) = agg_fragbitsV from lower_agg_fragbits, agg_fragbitsV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

end Equiv.Whole.GlueF6FullAggFrag
