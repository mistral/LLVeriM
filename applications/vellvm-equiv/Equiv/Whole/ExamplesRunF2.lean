import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon
import Equiv.Whole.F2

/-!
# Corpus instances of `equiv_F2`

For each F2 pair, the
pieces `equiv_F2` (`Whole/F2.lean`) needs and the conclusion it gives:
`inF2_`, `not_inF1fr_` (the pair is new at F2), `lower_`, `corrP_`, `fileOk_`, `start_`
(`startL` picks `@main`, function 0), `obs_` (Vellvm's observation, by `vstep`), one value
mutation `not_obs_` (through `ObsV.unique`) and `agree_X (h : F2Hyp)`.

`F2Hyp` is word for word `equiv_F2`'s statement (which takes no `intParamsD`
premise). `equiv_F2` is proved, so
`agree_X_F2 := agree_X (fun ι p m file => equiv_F2 ι p m file)` is the unconditional instance,
as in `ExamplesRunF1`; it depends on the 3 standard axioms only.

Pairs (9): array_nested (i32 35), struct_insert (42), vec_add (66), vec_icmp (20),
vec_phi (72), vec_shuffle (108), vec_trunc (1), vec_udiv_ub (UB) and the corpus program
s0_coverage_select_vec (5). Each observation is the recorded Vellvm run (`.vellvm-i`, the TSV's
obs column). Not here: call_agg and call_vec, which Corr rejects (by-value aggregate
parameters).

`vstep` evaluates expressions with `veval` at default transparency, which leaves the
well-founded aggregate operations unreduced. The dsimproc `vagg` reduces a closed application of
one of `aggConsts` at `.all` transparency, as `vwf` does: the step is definitional and the
kernel re-checks it. No `native_decide`. `vagg` and the `t2d_*` lemmas are in `ExamplesRunCommon`.
-/


namespace Equiv.Whole.ExamplesRunF2

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open Equiv.Whole.ExamplesRunF1 (agree_of_E1)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-- `equiv_F2`'s statement (`Whole/F2.lean`), as a hypothesis. -/
abbrev F2Hyp : Prop := ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF2 p →
    CorrP p m → FileOk file → E1 ι p m file

/-! ## `data/p3d-programs/F2/array_nested.ll` -/

def F2_array_nestedP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/array_nested.ll.v.ast"
def F2_array_nestedV : VProg := vellvm_prog% "data/p3d-programs/F2/array_nested.ll.v.ast"
def F2_array_nestedM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/array_nested.ll"
/-- Vellvm's observation of `array_nested.ll` (as `Equiv.Examples.P3dF2.F2_array_nestedObs`, the recorded run). -/
def F2_array_nestedObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 35)))

theorem inF2_F2_array_nested : Equiv.Fragment.InF2 F2_array_nestedP := by decide +kernel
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

theorem fileOk_F2_array_nested : FileOk "array_nested.ll" := by unfold FileOk; decide +kernel

theorem start_F2_array_nested : startL F2_array_nestedM "array_nested.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_array_nestedM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_array_nested : ObsV (runV F2_array_nestedP) F2_array_nestedObs := by
  unfold runV F2_array_nestedObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_array_nestedP] []))) = F2_array_nestedV from lower_F2_array_nested, F2_array_nestedV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `array_nested.ll`'s Vellvm observation is not `i32 36`. -/
theorem not_obs_F2_array_nested_36 : ¬ ObsV (runV F2_array_nestedP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 36)))) := by
  intro h
  have := ObsV.unique obs_F2_array_nested h
  unfold F2_array_nestedObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`array_nested.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_array_nested (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_array_nestedObs (ObsL (runL F2_array_nestedM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_array_nested corrP_F2_array_nested fileOk_F2_array_nested) start_F2_array_nested obs_F2_array_nested o

/-- `agree_F2_array_nested` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_array_nested_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_array_nestedObs (ObsL (runL F2_array_nestedM 0 (pure []) o)) :=
  agree_F2_array_nested (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `data/p3d-programs/F2/struct_insert.ll` -/

def F2_struct_insertP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/struct_insert.ll.v.ast"
def F2_struct_insertV : VProg := vellvm_prog% "data/p3d-programs/F2/struct_insert.ll.v.ast"
def F2_struct_insertM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/struct_insert.ll"
/-- Vellvm's observation of `struct_insert.ll` (as `Equiv.Examples.P3dF2.F2_struct_insertObs`, the recorded run). -/
def F2_struct_insertObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))

theorem inF2_F2_struct_insert : Equiv.Fragment.InF2 F2_struct_insertP := by decide +kernel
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

theorem fileOk_F2_struct_insert : FileOk "struct_insert.ll" := by unfold FileOk; decide +kernel

theorem start_F2_struct_insert : startL F2_struct_insertM "struct_insert.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_struct_insertM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_struct_insert : ObsV (runV F2_struct_insertP) F2_struct_insertObs := by
  unfold runV F2_struct_insertObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_struct_insertP] []))) = F2_struct_insertV from lower_F2_struct_insert, F2_struct_insertV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `struct_insert.ll`'s Vellvm observation is not `i32 43`. -/
theorem not_obs_F2_struct_insert_43 : ¬ ObsV (runV F2_struct_insertP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 43)))) := by
  intro h
  have := ObsV.unique obs_F2_struct_insert h
  unfold F2_struct_insertObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`struct_insert.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_struct_insert (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_struct_insertObs (ObsL (runL F2_struct_insertM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_struct_insert corrP_F2_struct_insert fileOk_F2_struct_insert) start_F2_struct_insert obs_F2_struct_insert o

/-- `agree_F2_struct_insert` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_struct_insert_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_struct_insertObs (ObsL (runL F2_struct_insertM 0 (pure []) o)) :=
  agree_F2_struct_insert (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `data/p3d-programs/F2/vec_add.ll` -/

def F2_vec_addP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_add.ll.v.ast"
def F2_vec_addV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_add.ll.v.ast"
def F2_vec_addM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_add.ll"
/-- Vellvm's observation of `vec_add.ll` (as `Equiv.Examples.P3dF2.F2_vec_addObs`, the recorded run). -/
def F2_vec_addObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 66)))

theorem inF2_F2_vec_add : Equiv.Fragment.InF2 F2_vec_addP := by decide +kernel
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

theorem fileOk_F2_vec_add : FileOk "vec_add.ll" := by unfold FileOk; decide +kernel

theorem start_F2_vec_add : startL F2_vec_addM "vec_add.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_vec_addM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_vec_add : ObsV (runV F2_vec_addP) F2_vec_addObs := by
  unfold runV F2_vec_addObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_vec_addP] []))) = F2_vec_addV from lower_F2_vec_add, F2_vec_addV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `vec_add.ll`'s Vellvm observation is not `i32 67`. -/
theorem not_obs_F2_vec_add_67 : ¬ ObsV (runV F2_vec_addP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 67)))) := by
  intro h
  have := ObsV.unique obs_F2_vec_add h
  unfold F2_vec_addObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`vec_add.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_vec_add (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_addObs (ObsL (runL F2_vec_addM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_vec_add corrP_F2_vec_add fileOk_F2_vec_add) start_F2_vec_add obs_F2_vec_add o

/-- `agree_F2_vec_add` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_vec_add_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_addObs (ObsL (runL F2_vec_addM 0 (pure []) o)) :=
  agree_F2_vec_add (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `data/p3d-programs/F2/vec_icmp.ll` -/

def F2_vec_icmpP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_icmp.ll.v.ast"
def F2_vec_icmpV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_icmp.ll.v.ast"
def F2_vec_icmpM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_icmp.ll"
/-- Vellvm's observation of `vec_icmp.ll` (as `Equiv.Examples.P3dF2.F2_vec_icmpObs`, the recorded run). -/
def F2_vec_icmpObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 20)))

theorem inF2_F2_vec_icmp : Equiv.Fragment.InF2 F2_vec_icmpP := by decide +kernel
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

theorem fileOk_F2_vec_icmp : FileOk "vec_icmp.ll" := by unfold FileOk; decide +kernel

theorem start_F2_vec_icmp : startL F2_vec_icmpM "vec_icmp.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_vec_icmpM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_vec_icmp : ObsV (runV F2_vec_icmpP) F2_vec_icmpObs := by
  unfold runV F2_vec_icmpObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_vec_icmpP] []))) = F2_vec_icmpV from lower_F2_vec_icmp, F2_vec_icmpV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `vec_icmp.ll`'s Vellvm observation is not `i32 21`. -/
theorem not_obs_F2_vec_icmp_21 : ¬ ObsV (runV F2_vec_icmpP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 21)))) := by
  intro h
  have := ObsV.unique obs_F2_vec_icmp h
  unfold F2_vec_icmpObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`vec_icmp.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_vec_icmp (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_icmpObs (ObsL (runL F2_vec_icmpM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_vec_icmp corrP_F2_vec_icmp fileOk_F2_vec_icmp) start_F2_vec_icmp obs_F2_vec_icmp o

/-- `agree_F2_vec_icmp` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_vec_icmp_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_icmpObs (ObsL (runL F2_vec_icmpM 0 (pure []) o)) :=
  agree_F2_vec_icmp (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `data/p3d-programs/F2/vec_phi.ll` -/

def F2_vec_phiP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_phi.ll.v.ast"
def F2_vec_phiV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_phi.ll.v.ast"
def F2_vec_phiM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_phi.ll"
/-- Vellvm's observation of `vec_phi.ll` (as `Equiv.Examples.P3dF2.F2_vec_phiObs`, the recorded run). -/
def F2_vec_phiObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 72)))

theorem inF2_F2_vec_phi : Equiv.Fragment.InF2 F2_vec_phiP := by decide +kernel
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

theorem fileOk_F2_vec_phi : FileOk "vec_phi.ll" := by unfold FileOk; decide +kernel

theorem start_F2_vec_phi : startL F2_vec_phiM "vec_phi.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_vec_phiM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_vec_phi : ObsV (runV F2_vec_phiP) F2_vec_phiObs := by
  unfold runV F2_vec_phiObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_vec_phiP] []))) = F2_vec_phiV from lower_F2_vec_phi, F2_vec_phiV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `vec_phi.ll`'s Vellvm observation is not `i32 73`. -/
theorem not_obs_F2_vec_phi_73 : ¬ ObsV (runV F2_vec_phiP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 73)))) := by
  intro h
  have := ObsV.unique obs_F2_vec_phi h
  unfold F2_vec_phiObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`vec_phi.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_vec_phi (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_phiObs (ObsL (runL F2_vec_phiM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_vec_phi corrP_F2_vec_phi fileOk_F2_vec_phi) start_F2_vec_phi obs_F2_vec_phi o

/-- `agree_F2_vec_phi` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_vec_phi_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_phiObs (ObsL (runL F2_vec_phiM 0 (pure []) o)) :=
  agree_F2_vec_phi (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `data/p3d-programs/F2/vec_shuffle.ll` -/

def F2_vec_shuffleP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_shuffle.ll.v.ast"
def F2_vec_shuffleV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_shuffle.ll.v.ast"
def F2_vec_shuffleM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_shuffle.ll"
/-- Vellvm's observation of `vec_shuffle.ll` (as `Equiv.Examples.P3dF2.F2_vec_shuffleObs`, the recorded run). -/
def F2_vec_shuffleObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 108)))

theorem inF2_F2_vec_shuffle : Equiv.Fragment.InF2 F2_vec_shuffleP := by decide +kernel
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

theorem fileOk_F2_vec_shuffle : FileOk "vec_shuffle.ll" := by unfold FileOk; decide +kernel

theorem start_F2_vec_shuffle : startL F2_vec_shuffleM "vec_shuffle.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_vec_shuffleM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_vec_shuffle : ObsV (runV F2_vec_shuffleP) F2_vec_shuffleObs := by
  unfold runV F2_vec_shuffleObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_vec_shuffleP] []))) = F2_vec_shuffleV from lower_F2_vec_shuffle, F2_vec_shuffleV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `vec_shuffle.ll`'s Vellvm observation is not `i32 109`. -/
theorem not_obs_F2_vec_shuffle_109 : ¬ ObsV (runV F2_vec_shuffleP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 109)))) := by
  intro h
  have := ObsV.unique obs_F2_vec_shuffle h
  unfold F2_vec_shuffleObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`vec_shuffle.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_vec_shuffle (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_shuffleObs (ObsL (runL F2_vec_shuffleM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_vec_shuffle corrP_F2_vec_shuffle fileOk_F2_vec_shuffle) start_F2_vec_shuffle obs_F2_vec_shuffle o

/-- `agree_F2_vec_shuffle` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_vec_shuffle_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_shuffleObs (ObsL (runL F2_vec_shuffleM 0 (pure []) o)) :=
  agree_F2_vec_shuffle (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `data/p3d-programs/F2/vec_trunc.ll` -/

def F2_vec_truncP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_trunc.ll.v.ast"
def F2_vec_truncV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_trunc.ll.v.ast"
def F2_vec_truncM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_trunc.ll"
/-- Vellvm's observation of `vec_trunc.ll` (as `Equiv.Examples.P3dF2.F2_vec_truncObs`, the recorded run). -/
def F2_vec_truncObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

theorem inF2_F2_vec_trunc : Equiv.Fragment.InF2 F2_vec_truncP := by decide +kernel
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

theorem fileOk_F2_vec_trunc : FileOk "vec_trunc.ll" := by unfold FileOk; decide +kernel

theorem start_F2_vec_trunc : startL F2_vec_truncM "vec_trunc.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_vec_truncM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_vec_trunc : ObsV (runV F2_vec_truncP) F2_vec_truncObs := by
  unfold runV F2_vec_truncObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_vec_truncP] []))) = F2_vec_truncV from lower_F2_vec_trunc, F2_vec_truncV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `vec_trunc.ll`'s Vellvm observation is not `i32 2`. -/
theorem not_obs_F2_vec_trunc_2 : ¬ ObsV (runV F2_vec_truncP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))) := by
  intro h
  have := ObsV.unique obs_F2_vec_trunc h
  unfold F2_vec_truncObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`vec_trunc.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_vec_trunc (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_truncObs (ObsL (runL F2_vec_truncM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_vec_trunc corrP_F2_vec_trunc fileOk_F2_vec_trunc) start_F2_vec_trunc obs_F2_vec_trunc o

/-- `agree_F2_vec_trunc` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_vec_trunc_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_truncObs (ObsL (runL F2_vec_truncM 0 (pure []) o)) :=
  agree_F2_vec_trunc (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `data/p3d-programs/F2/vec_udiv_ub.ll` -/

def F2_vec_udiv_ubP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_udiv_ub.ll.v.ast"
def F2_vec_udiv_ubV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_udiv_ub.ll.v.ast"
def F2_vec_udiv_ubM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_udiv_ub.ll"
/-- Vellvm's observation of `vec_udiv_ub.ll` (as `Equiv.Examples.P3dF2.F2_vec_udiv_ubObs`, the recorded run). -/
def F2_vec_udiv_ubObs : Obs dvalue := .fin {} .ub

theorem inF2_F2_vec_udiv_ub : Equiv.Fragment.InF2 F2_vec_udiv_ubP := by decide +kernel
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

theorem fileOk_F2_vec_udiv_ub : FileOk "vec_udiv_ub.ll" := by unfold FileOk; decide +kernel

theorem start_F2_vec_udiv_ub : startL F2_vec_udiv_ubM "vec_udiv_ub.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F2_vec_udiv_ubM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F2_vec_udiv_ub : ObsV (runV F2_vec_udiv_ubP) F2_vec_udiv_ubObs := by
  unfold runV F2_vec_udiv_ubObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F2_vec_udiv_ubP] []))) = F2_vec_udiv_ubV from lower_F2_vec_udiv_ub, F2_vec_udiv_ubV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `vec_udiv_ub.ll` does not return `i32 0` in Vellvm (it is UB). -/
theorem not_obs_F2_vec_udiv_ub_ret0 : ¬ ObsV (runV F2_vec_udiv_ubP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_F2_vec_udiv_ub h
  unfold F2_vec_udiv_ubObs at this
  injection this with _ he
  cases he

/-- **`vec_udiv_ub.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_F2_vec_udiv_ub (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_udiv_ubObs (ObsL (runL F2_vec_udiv_ubM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_F2_vec_udiv_ub corrP_F2_vec_udiv_ub fileOk_F2_vec_udiv_ub) start_F2_vec_udiv_ub obs_F2_vec_udiv_ub o

/-- `agree_F2_vec_udiv_ub` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_F2_vec_udiv_ub_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F2_vec_udiv_ubObs (ObsL (runL F2_vec_udiv_ubM 0 (pure []) o)) :=
  agree_F2_vec_udiv_ub (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

/-! ## `third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll` -/

def s0_coverage_select_vecP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll.v.ast"
def s0_coverage_select_vecV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll.v.ast"
def s0_coverage_select_vecM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll"
/-- Vellvm's observation of `select_vec.ll` (as `Equiv.Examples.P3dF2.s0_coverage_select_vecObs`, the recorded run). -/
def s0_coverage_select_vecObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))

theorem inF2_s0_coverage_select_vec : Equiv.Fragment.InF2 s0_coverage_select_vecP := by decide +kernel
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

theorem fileOk_s0_coverage_select_vec : FileOk "select_vec.ll" := by unfold FileOk; decide +kernel

theorem start_s0_coverage_select_vec : startL s0_coverage_select_vecM "select_vec.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_coverage_select_vecM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_coverage_select_vec : ObsV (runV s0_coverage_select_vecP) s0_coverage_select_vecObs := by
  unfold runV s0_coverage_select_vecObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_coverage_select_vecP] []))) = s0_coverage_select_vecV from lower_s0_coverage_select_vec, s0_coverage_select_vecV, vagg]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- Value mutation: `select_vec.ll`'s Vellvm observation is not `i32 6`. -/
theorem not_obs_s0_coverage_select_vec_6 : ¬ ObsV (runV s0_coverage_select_vecP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 6)))) := by
  intro h
  have := ObsV.unique obs_s0_coverage_select_vec h
  unfold s0_coverage_select_vecObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`select_vec.ll` once `equiv_F2` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_s0_coverage_select_vec (h : F2Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) s0_coverage_select_vecObs (ObsL (runL s0_coverage_select_vecM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF2_s0_coverage_select_vec corrP_s0_coverage_select_vec fileOk_s0_coverage_select_vec) start_s0_coverage_select_vec obs_s0_coverage_select_vec o

/-- `agree_s0_coverage_select_vec` with `equiv_F2` (`Whole/F2.lean`): the hypothesis drops out once F2 is proved. -/
theorem agree_s0_coverage_select_vec_F2 (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) s0_coverage_select_vecObs (ObsL (runL s0_coverage_select_vecM 0 (pure []) o)) :=
  agree_s0_coverage_select_vec (fun ι p m file => Equiv.Whole.equiv_F2 ι p m file) ι o

end Equiv.Whole.ExamplesRunF2
