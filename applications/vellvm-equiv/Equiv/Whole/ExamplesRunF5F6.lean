import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon
import Equiv.FragmentXMono
import Equiv.Whole.F5

/-!
# Corpus instances of the F5 and F6 whole-program statements

For each pair in the F5/F6 corpus,
the pieces the whole-program statement needs and the conclusion it gives: `inF5_`/`inF6_`
(`inF6fr_` with `not_inF6_` for the F6fr-only pair), `not_inF4fr_`/`not_inF5fr_` (the pair is new
at its level), `lower_`, `corrP_`, `fileOk_`, `start_` (`startL` picks `@main`), `obs_` (Vellvm's
observation, by `vstep`), one value mutation `not_obs_` (through `ObsV.unique`) and
`agree_X (h : equiv_F5_stmt/F6Hyp/F6frHyp)`; the F5 pairs also prove the rest of `equiv_F5`'s
premises (`scalarParams_`, `argc_`, `runHyp_`), its rule-6 instances.

**Form E3.** `CLAIMS.md`'s table of the main theorems states the F5 (and F5fr) whole-program
theorem as E3 (some oracle gives Vellvm's outcome; the sign and payload of a NaN result are
LLVM2Lean's choice, D-0011), and F6 inherits it (observed addresses, D-0020), stated as E3 with an
oracle built from Vellvm's run.
`E3` is `Equiv.Whole.Defs`'s (with `E1.E3` and `agree_of_E3`), `Whole.equiv_F5_stmt` is the statement of `equiv_F5` (`Whole/F5.lean`), and `F6Hyp`, `F6frHyp`
are the placeholders for `equiv_F6`, `equiv_F6fr` (InFk → CorrP → FileOk → E3).
The two pairs governed by a difference entry use
that entry's allowed-outcome form, which is E3 in both cases: `F5_qnan_uno` (D-0011) and
`s0_fidelity_ptraddr` (D-0020: Vellvm 44, LLVM2Lean det 48; E3 reached at `[0,0,44]`,
`Equiv.Differences.D0020.D0020_e3`). Neither is stated as E1.

Pairs: F5 (11) bitcast_float (129), fadd_double (7), fcmp_branch (128), fcmp_float (2), fneg (3),
fpext_fptrunc (10), fptosi_poison (poison), itofp (33), qnan_uno (1), fidelity/fnan (0),
llvm-arith/float/subnormal_float (0); F6 (14) null_int (1), ptr_icmp (3), ptrdiff (24),
fidelity/ptr_agg_int (1), fidelity/ptraddr (44), and the provenance programs gep_inbounds_oob (UB),
gep_inbounds_sole (11), misaligned (UB), oob_inside (UB), roundtrip_offset (7), slice_ops (35,
F6fr only), tagged (102), transitive (33), two_contrib (11). Each observation is the recorded
Vellvm run (`Equiv.Examples.P3dF5`/`P3dF6`), and each is proved by `vstep`: no `native_decide`,
and no `vellvm -i` hypothesis.
-/

namespace Equiv.Whole.ExamplesRunF5F6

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

open Equiv.Bridge (PtrMap ValRel)

/-- The F6 whole-program statement (placeholder until `equiv_F6` is on origin), E3 as F5. -/
abbrev F6Hyp : Prop := ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF6 p → CorrP p m → FileOk file → E3 ι p m file

/-- The F6fr whole-program statement (placeholder until `equiv_F6fr` is on origin), E3 as F6. -/
abbrev F6frHyp : Prop := ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF6fr p → CorrP p m → FileOk file → E3 ι p m file


/-! ## `data/p3d-programs/F5/bitcast_float.ll` (F5) -/

def F5_bitcast_floatP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/bitcast_float.ll.v.ast"
def F5_bitcast_floatV : VProg := vellvm_prog% "data/p3d-programs/F5/bitcast_float.ll.v.ast"
def F5_bitcast_floatM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/bitcast_float.ll"
/-- Vellvm's observation of `bitcast_float.ll` (as `Equiv.Examples.P3dF5.F5_bitcast_floatObs`, the recorded run). -/
def F5_bitcast_floatObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 129)))

theorem inF5_F5_bitcast_float : Equiv.Fragment.InF5 F5_bitcast_floatP := by decide +kernel
theorem not_inF4fr_F5_bitcast_float : ¬ Equiv.Fragment.InF4fr F5_bitcast_floatP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_bitcast_float : lower F5_bitcast_floatP = F5_bitcast_floatV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_bitcast_floatP, F5_bitcast_floatV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_bitcast_float : CorrP F5_bitcast_floatP F5_bitcast_floatM :=
  ⟨lower_F5_bitcast_float ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_bitcast_float : FileOk "bitcast_float.ll" := by unfold FileOk; decide +kernel

theorem start_F5_bitcast_float : startL F5_bitcast_floatM "bitcast_float.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_bitcast_floatM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_bitcast_float : ObsV (runV F5_bitcast_floatP) F5_bitcast_floatObs := by
  unfold runV F5_bitcast_floatObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_bitcast_floatP] []))) = F5_bitcast_floatV from lower_F5_bitcast_float, F5_bitcast_floatV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `bitcast_float.ll`'s Vellvm observation is not `i32 130`. -/
theorem not_obs_F5_bitcast_float_130 : ¬ ObsV (runV F5_bitcast_floatP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 130)))) := by
  intro h
  have := ObsV.unique obs_F5_bitcast_float h
  unfold F5_bitcast_floatObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_bitcast_float : Equiv.Corr.scalarParamsD5 F5_bitcast_floatP = true := by decide +kernel

theorem argc_F5_bitcast_float : GlueF3.ArgcFileOk F5_bitcast_floatM "bitcast_float.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_bitcast_floatM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_bitcast_float`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_bitcast_float : GlueF4.RunHypF4 F5_bitcast_floatP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_bitcast_float]; decide +kernel) (by rw [lower_F5_bitcast_float]; decide +kernel)

/-- **`bitcast_float.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_bitcast_float (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_bitcast_floatObs (ObsL (runL F5_bitcast_floatM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_bitcast_float scalarParams_F5_bitcast_float corrP_F5_bitcast_float fileOk_F5_bitcast_float argc_F5_bitcast_float runHyp_F5_bitcast_float) start_F5_bitcast_float obs_F5_bitcast_float

/-! ## `data/p3d-programs/F5/fadd_double.ll` (F5) -/

def F5_fadd_doubleP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fadd_double.ll.v.ast"
def F5_fadd_doubleV : VProg := vellvm_prog% "data/p3d-programs/F5/fadd_double.ll.v.ast"
def F5_fadd_doubleM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fadd_double.ll"
/-- Vellvm's observation of `fadd_double.ll` (as `Equiv.Examples.P3dF5.F5_fadd_doubleObs`, the recorded run). -/
def F5_fadd_doubleObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))

theorem inF5_F5_fadd_double : Equiv.Fragment.InF5 F5_fadd_doubleP := by decide +kernel
theorem not_inF4fr_F5_fadd_double : ¬ Equiv.Fragment.InF4fr F5_fadd_doubleP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_fadd_double : lower F5_fadd_doubleP = F5_fadd_doubleV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fadd_doubleP, F5_fadd_doubleV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_fadd_double : CorrP F5_fadd_doubleP F5_fadd_doubleM :=
  ⟨lower_F5_fadd_double ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_fadd_double : FileOk "fadd_double.ll" := by unfold FileOk; decide +kernel

theorem start_F5_fadd_double : startL F5_fadd_doubleM "fadd_double.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_fadd_doubleM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_fadd_double : ObsV (runV F5_fadd_doubleP) F5_fadd_doubleObs := by
  unfold runV F5_fadd_doubleObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_fadd_doubleP] []))) = F5_fadd_doubleV from lower_F5_fadd_double, F5_fadd_doubleV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `fadd_double.ll`'s Vellvm observation is not `i32 8`. -/
theorem not_obs_F5_fadd_double_8 : ¬ ObsV (runV F5_fadd_doubleP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))) := by
  intro h
  have := ObsV.unique obs_F5_fadd_double h
  unfold F5_fadd_doubleObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_fadd_double : Equiv.Corr.scalarParamsD5 F5_fadd_doubleP = true := by decide +kernel

theorem argc_F5_fadd_double : GlueF3.ArgcFileOk F5_fadd_doubleM "fadd_double.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_fadd_doubleM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_fadd_double`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_fadd_double : GlueF4.RunHypF4 F5_fadd_doubleP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_fadd_double]; decide +kernel) (by rw [lower_F5_fadd_double]; decide +kernel)

/-- **`fadd_double.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_fadd_double (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_fadd_doubleObs (ObsL (runL F5_fadd_doubleM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_fadd_double scalarParams_F5_fadd_double corrP_F5_fadd_double fileOk_F5_fadd_double argc_F5_fadd_double runHyp_F5_fadd_double) start_F5_fadd_double obs_F5_fadd_double

/-! ## `data/p3d-programs/F5/fcmp_branch.ll` (F5) -/

def F5_fcmp_branchP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fcmp_branch.ll.v.ast"
def F5_fcmp_branchV : VProg := vellvm_prog% "data/p3d-programs/F5/fcmp_branch.ll.v.ast"
def F5_fcmp_branchM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fcmp_branch.ll"
/-- Vellvm's observation of `fcmp_branch.ll` (as `Equiv.Examples.P3dF5.F5_fcmp_branchObs`, the recorded run). -/
def F5_fcmp_branchObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 128)))

theorem inF5_F5_fcmp_branch : Equiv.Fragment.InF5 F5_fcmp_branchP := by decide +kernel
theorem not_inF4fr_F5_fcmp_branch : ¬ Equiv.Fragment.InF4fr F5_fcmp_branchP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_fcmp_branch : lower F5_fcmp_branchP = F5_fcmp_branchV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fcmp_branchP, F5_fcmp_branchV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_fcmp_branch : CorrP F5_fcmp_branchP F5_fcmp_branchM :=
  ⟨lower_F5_fcmp_branch ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_fcmp_branch : FileOk "fcmp_branch.ll" := by unfold FileOk; decide +kernel

theorem start_F5_fcmp_branch : startL F5_fcmp_branchM "fcmp_branch.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_fcmp_branchM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_fcmp_branch : ObsV (runV F5_fcmp_branchP) F5_fcmp_branchObs := by
  unfold runV F5_fcmp_branchObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_fcmp_branchP] []))) = F5_fcmp_branchV from lower_F5_fcmp_branch, F5_fcmp_branchV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `fcmp_branch.ll`'s Vellvm observation is not `i32 129`. -/
theorem not_obs_F5_fcmp_branch_129 : ¬ ObsV (runV F5_fcmp_branchP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 129)))) := by
  intro h
  have := ObsV.unique obs_F5_fcmp_branch h
  unfold F5_fcmp_branchObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_fcmp_branch : Equiv.Corr.scalarParamsD5 F5_fcmp_branchP = true := by decide +kernel

theorem argc_F5_fcmp_branch : GlueF3.ArgcFileOk F5_fcmp_branchM "fcmp_branch.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_fcmp_branchM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_fcmp_branch`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_fcmp_branch : GlueF4.RunHypF4 F5_fcmp_branchP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_fcmp_branch]; decide +kernel) (by rw [lower_F5_fcmp_branch]; decide +kernel)

/-- **`fcmp_branch.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_fcmp_branch (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_fcmp_branchObs (ObsL (runL F5_fcmp_branchM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_fcmp_branch scalarParams_F5_fcmp_branch corrP_F5_fcmp_branch fileOk_F5_fcmp_branch argc_F5_fcmp_branch runHyp_F5_fcmp_branch) start_F5_fcmp_branch obs_F5_fcmp_branch

/-! ## `data/p3d-programs/F5/fcmp_float.ll` (F5) -/

def F5_fcmp_floatP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fcmp_float.ll.v.ast"
def F5_fcmp_floatV : VProg := vellvm_prog% "data/p3d-programs/F5/fcmp_float.ll.v.ast"
def F5_fcmp_floatM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fcmp_float.ll"
/-- Vellvm's observation of `fcmp_float.ll` (as `Equiv.Examples.P3dF5.F5_fcmp_floatObs`, the recorded run). -/
def F5_fcmp_floatObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))

theorem inF5_F5_fcmp_float : Equiv.Fragment.InF5 F5_fcmp_floatP := by decide +kernel
theorem not_inF4fr_F5_fcmp_float : ¬ Equiv.Fragment.InF4fr F5_fcmp_floatP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_fcmp_float : lower F5_fcmp_floatP = F5_fcmp_floatV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fcmp_floatP, F5_fcmp_floatV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_fcmp_float : CorrP F5_fcmp_floatP F5_fcmp_floatM :=
  ⟨lower_F5_fcmp_float ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_fcmp_float : FileOk "fcmp_float.ll" := by unfold FileOk; decide +kernel

theorem start_F5_fcmp_float : startL F5_fcmp_floatM "fcmp_float.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_fcmp_floatM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_fcmp_float : ObsV (runV F5_fcmp_floatP) F5_fcmp_floatObs := by
  unfold runV F5_fcmp_floatObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_fcmp_floatP] []))) = F5_fcmp_floatV from lower_F5_fcmp_float, F5_fcmp_floatV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `fcmp_float.ll`'s Vellvm observation is not `i32 3`. -/
theorem not_obs_F5_fcmp_float_3 : ¬ ObsV (runV F5_fcmp_floatP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))) := by
  intro h
  have := ObsV.unique obs_F5_fcmp_float h
  unfold F5_fcmp_floatObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_fcmp_float : Equiv.Corr.scalarParamsD5 F5_fcmp_floatP = true := by decide +kernel

theorem argc_F5_fcmp_float : GlueF3.ArgcFileOk F5_fcmp_floatM "fcmp_float.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_fcmp_floatM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_fcmp_float`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_fcmp_float : GlueF4.RunHypF4 F5_fcmp_floatP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_fcmp_float]; decide +kernel) (by rw [lower_F5_fcmp_float]; decide +kernel)

/-- **`fcmp_float.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_fcmp_float (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_fcmp_floatObs (ObsL (runL F5_fcmp_floatM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_fcmp_float scalarParams_F5_fcmp_float corrP_F5_fcmp_float fileOk_F5_fcmp_float argc_F5_fcmp_float runHyp_F5_fcmp_float) start_F5_fcmp_float obs_F5_fcmp_float

/-! ## `data/p3d-programs/F5/fneg.ll` (F5) -/

def F5_fnegP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fneg.ll.v.ast"
def F5_fnegV : VProg := vellvm_prog% "data/p3d-programs/F5/fneg.ll.v.ast"
def F5_fnegM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fneg.ll"
/-- Vellvm's observation of `fneg.ll` (as `Equiv.Examples.P3dF5.F5_fnegObs`, the recorded run). -/
def F5_fnegObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))

theorem inF5_F5_fneg : Equiv.Fragment.InF5 F5_fnegP := by decide +kernel
theorem not_inF4fr_F5_fneg : ¬ Equiv.Fragment.InF4fr F5_fnegP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_fneg : lower F5_fnegP = F5_fnegV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fnegP, F5_fnegV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_fneg : CorrP F5_fnegP F5_fnegM :=
  ⟨lower_F5_fneg ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_fneg : FileOk "fneg.ll" := by unfold FileOk; decide +kernel

theorem start_F5_fneg : startL F5_fnegM "fneg.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_fnegM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_fneg : ObsV (runV F5_fnegP) F5_fnegObs := by
  unfold runV F5_fnegObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_fnegP] []))) = F5_fnegV from lower_F5_fneg, F5_fnegV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `fneg.ll`'s Vellvm observation is not `i32 4`. -/
theorem not_obs_F5_fneg_4 : ¬ ObsV (runV F5_fnegP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4)))) := by
  intro h
  have := ObsV.unique obs_F5_fneg h
  unfold F5_fnegObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_fneg : Equiv.Corr.scalarParamsD5 F5_fnegP = true := by decide +kernel

theorem argc_F5_fneg : GlueF3.ArgcFileOk F5_fnegM "fneg.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_fnegM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_fneg`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_fneg : GlueF4.RunHypF4 F5_fnegP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_fneg]; decide +kernel) (by rw [lower_F5_fneg]; decide +kernel)

/-- **`fneg.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_fneg (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_fnegObs (ObsL (runL F5_fnegM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_fneg scalarParams_F5_fneg corrP_F5_fneg fileOk_F5_fneg argc_F5_fneg runHyp_F5_fneg) start_F5_fneg obs_F5_fneg

/-! ## `data/p3d-programs/F5/fpext_fptrunc.ll` (F5) -/

def F5_fpext_fptruncP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fpext_fptrunc.ll.v.ast"
def F5_fpext_fptruncV : VProg := vellvm_prog% "data/p3d-programs/F5/fpext_fptrunc.ll.v.ast"
def F5_fpext_fptruncM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fpext_fptrunc.ll"
/-- Vellvm's observation of `fpext_fptrunc.ll` (as `Equiv.Examples.P3dF5.F5_fpext_fptruncObs`, the recorded run). -/
def F5_fpext_fptruncObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 10)))

theorem inF5_F5_fpext_fptrunc : Equiv.Fragment.InF5 F5_fpext_fptruncP := by decide +kernel
theorem not_inF4fr_F5_fpext_fptrunc : ¬ Equiv.Fragment.InF4fr F5_fpext_fptruncP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_fpext_fptrunc : lower F5_fpext_fptruncP = F5_fpext_fptruncV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fpext_fptruncP, F5_fpext_fptruncV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_fpext_fptrunc : CorrP F5_fpext_fptruncP F5_fpext_fptruncM :=
  ⟨lower_F5_fpext_fptrunc ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_fpext_fptrunc : FileOk "fpext_fptrunc.ll" := by unfold FileOk; decide +kernel

theorem start_F5_fpext_fptrunc : startL F5_fpext_fptruncM "fpext_fptrunc.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_fpext_fptruncM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_fpext_fptrunc : ObsV (runV F5_fpext_fptruncP) F5_fpext_fptruncObs := by
  unfold runV F5_fpext_fptruncObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_fpext_fptruncP] []))) = F5_fpext_fptruncV from lower_F5_fpext_fptrunc, F5_fpext_fptruncV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `fpext_fptrunc.ll`'s Vellvm observation is not `i32 11`. -/
theorem not_obs_F5_fpext_fptrunc_11 : ¬ ObsV (runV F5_fpext_fptruncP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))) := by
  intro h
  have := ObsV.unique obs_F5_fpext_fptrunc h
  unfold F5_fpext_fptruncObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_fpext_fptrunc : Equiv.Corr.scalarParamsD5 F5_fpext_fptruncP = true := by decide +kernel

theorem argc_F5_fpext_fptrunc : GlueF3.ArgcFileOk F5_fpext_fptruncM "fpext_fptrunc.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_fpext_fptruncM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_fpext_fptrunc`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_fpext_fptrunc : GlueF4.RunHypF4 F5_fpext_fptruncP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_fpext_fptrunc]; decide +kernel) (by rw [lower_F5_fpext_fptrunc]; decide +kernel)

/-- **`fpext_fptrunc.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_fpext_fptrunc (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_fpext_fptruncObs (ObsL (runL F5_fpext_fptruncM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_fpext_fptrunc scalarParams_F5_fpext_fptrunc corrP_F5_fpext_fptrunc fileOk_F5_fpext_fptrunc argc_F5_fpext_fptrunc runHyp_F5_fpext_fptrunc) start_F5_fpext_fptrunc obs_F5_fpext_fptrunc

/-! ## `data/p3d-programs/F5/fptosi_poison.ll` (F5) -/

def F5_fptosi_poisonP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fptosi_poison.ll.v.ast"
def F5_fptosi_poisonV : VProg := vellvm_prog% "data/p3d-programs/F5/fptosi_poison.ll.v.ast"
def F5_fptosi_poisonM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fptosi_poison.ll"
/-- Vellvm's observation of `fptosi_poison.ll` (as `Equiv.Examples.P3dF5.F5_fptosi_poisonObs`, the recorded run). -/
def F5_fptosi_poisonObs : Obs dvalue := .fin {} (.ret DVALUE_Poison)

theorem inF5_F5_fptosi_poison : Equiv.Fragment.InF5 F5_fptosi_poisonP := by decide +kernel
theorem not_inF4fr_F5_fptosi_poison : ¬ Equiv.Fragment.InF4fr F5_fptosi_poisonP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_fptosi_poison : lower F5_fptosi_poisonP = F5_fptosi_poisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fptosi_poisonP, F5_fptosi_poisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_fptosi_poison : CorrP F5_fptosi_poisonP F5_fptosi_poisonM :=
  ⟨lower_F5_fptosi_poison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_fptosi_poison : FileOk "fptosi_poison.ll" := by unfold FileOk; decide +kernel

theorem start_F5_fptosi_poison : startL F5_fptosi_poisonM "fptosi_poison.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_fptosi_poisonM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_fptosi_poison : ObsV (runV F5_fptosi_poisonP) F5_fptosi_poisonObs := by
  unfold runV F5_fptosi_poisonObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_fptosi_poisonP] []))) = F5_fptosi_poisonV from lower_F5_fptosi_poison, F5_fptosi_poisonV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `fptosi_poison.ll` returns `poison` in Vellvm, not `i32 0`. -/
theorem not_obs_F5_fptosi_poison_ret0 : ¬ ObsV (runV F5_fptosi_poisonP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_F5_fptosi_poison h
  unfold F5_fptosi_poisonObs at this
  injection this with _ he
  injection he with he
  cases he

theorem scalarParams_F5_fptosi_poison : Equiv.Corr.scalarParamsD5 F5_fptosi_poisonP = true := by decide +kernel

theorem argc_F5_fptosi_poison : GlueF3.ArgcFileOk F5_fptosi_poisonM "fptosi_poison.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_fptosi_poisonM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_fptosi_poison`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_fptosi_poison : GlueF4.RunHypF4 F5_fptosi_poisonP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_fptosi_poison]; decide +kernel) (by rw [lower_F5_fptosi_poison]; decide +kernel)

/-- **`fptosi_poison.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_fptosi_poison (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_fptosi_poisonObs (ObsL (runL F5_fptosi_poisonM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_fptosi_poison scalarParams_F5_fptosi_poison corrP_F5_fptosi_poison fileOk_F5_fptosi_poison argc_F5_fptosi_poison runHyp_F5_fptosi_poison) start_F5_fptosi_poison obs_F5_fptosi_poison

/-! ## `data/p3d-programs/F5/itofp.ll` (F5) -/

def F5_itofpP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/itofp.ll.v.ast"
def F5_itofpV : VProg := vellvm_prog% "data/p3d-programs/F5/itofp.ll.v.ast"
def F5_itofpM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/itofp.ll"
/-- Vellvm's observation of `itofp.ll` (as `Equiv.Examples.P3dF5.F5_itofpObs`, the recorded run). -/
def F5_itofpObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 33)))

theorem inF5_F5_itofp : Equiv.Fragment.InF5 F5_itofpP := by decide +kernel
theorem not_inF4fr_F5_itofp : ¬ Equiv.Fragment.InF4fr F5_itofpP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_itofp : lower F5_itofpP = F5_itofpV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_itofpP, F5_itofpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_itofp : CorrP F5_itofpP F5_itofpM :=
  ⟨lower_F5_itofp ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_itofp : FileOk "itofp.ll" := by unfold FileOk; decide +kernel

theorem start_F5_itofp : startL F5_itofpM "itofp.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_itofpM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_itofp : ObsV (runV F5_itofpP) F5_itofpObs := by
  unfold runV F5_itofpObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_itofpP] []))) = F5_itofpV from lower_F5_itofp, F5_itofpV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `itofp.ll`'s Vellvm observation is not `i32 34`. -/
theorem not_obs_F5_itofp_34 : ¬ ObsV (runV F5_itofpP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 34)))) := by
  intro h
  have := ObsV.unique obs_F5_itofp h
  unfold F5_itofpObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_itofp : Equiv.Corr.scalarParamsD5 F5_itofpP = true := by decide +kernel

theorem argc_F5_itofp : GlueF3.ArgcFileOk F5_itofpM "itofp.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_itofpM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_itofp`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_itofp : GlueF4.RunHypF4 F5_itofpP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_itofp]; decide +kernel) (by rw [lower_F5_itofp]; decide +kernel)

/-- **`itofp.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F5_itofp (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_itofpObs (ObsL (runL F5_itofpM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_itofp scalarParams_F5_itofp corrP_F5_itofp fileOk_F5_itofp argc_F5_itofp runHyp_F5_itofp) start_F5_itofp obs_F5_itofp

/-! ## `data/p3d-programs/F5/qnan_uno.ll` (F5), D-0011 -/

def F5_qnan_unoP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/qnan_uno.ll.v.ast"
def F5_qnan_unoV : VProg := vellvm_prog% "data/p3d-programs/F5/qnan_uno.ll.v.ast"
def F5_qnan_unoM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/qnan_uno.ll"
/-- Vellvm's observation of `qnan_uno.ll` (as `Equiv.Examples.P3dF5.F5_qnan_unoObs`, the recorded run). -/
def F5_qnan_unoObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

theorem inF5_F5_qnan_uno : Equiv.Fragment.InF5 F5_qnan_unoP := by decide +kernel
theorem not_inF4fr_F5_qnan_uno : ¬ Equiv.Fragment.InF4fr F5_qnan_unoP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F5_qnan_uno : lower F5_qnan_unoP = F5_qnan_unoV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_qnan_unoP, F5_qnan_unoV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F5_qnan_uno : CorrP F5_qnan_unoP F5_qnan_unoM :=
  ⟨lower_F5_qnan_uno ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F5_qnan_uno : FileOk "qnan_uno.ll" := by unfold FileOk; decide +kernel

theorem start_F5_qnan_uno : startL F5_qnan_unoM "qnan_uno.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F5_qnan_unoM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F5_qnan_uno : ObsV (runV F5_qnan_unoP) F5_qnan_unoObs := by
  unfold runV F5_qnan_unoObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F5_qnan_unoP] []))) = F5_qnan_unoV from lower_F5_qnan_uno, F5_qnan_unoV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `qnan_uno.ll`'s Vellvm observation is not `i32 2`. -/
theorem not_obs_F5_qnan_uno_2 : ¬ ObsV (runV F5_qnan_unoP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))) := by
  intro h
  have := ObsV.unique obs_F5_qnan_uno h
  unfold F5_qnan_unoObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F5_qnan_uno : Equiv.Corr.scalarParamsD5 F5_qnan_unoP = true := by decide +kernel

theorem argc_F5_qnan_uno : GlueF3.ArgcFileOk F5_qnan_unoM "qnan_uno.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F5_qnan_unoM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `F5_qnan_uno`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_F5_qnan_uno : GlueF4.RunHypF4 F5_qnan_unoP :=
  GlueF5.runHypF4_callFree (by rw [lower_F5_qnan_uno]; decide +kernel) (by rw [lower_F5_qnan_uno]; decide +kernel)

/-- **`qnan_uno.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation.
D-0011 (both-allowed: the sign and payload of a NaN result are LLVM2Lean's choice) is the entry
that governs this pair; its allowed-outcome form is E3, which is what `equiv_F5_stmt` states. The program
reads its NaN only through `fcmp uno`/`ord`, which do not depend on the payload. -/
theorem agree_F5_qnan_uno (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F5_qnan_unoObs (ObsL (runL F5_qnan_unoM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_F5_qnan_uno scalarParams_F5_qnan_uno corrP_F5_qnan_uno fileOk_F5_qnan_uno argc_F5_qnan_uno runHyp_F5_qnan_uno) start_F5_qnan_uno obs_F5_qnan_uno

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll` (F5) -/

def s0_fidelity_fnanP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll.v.ast"
def s0_fidelity_fnanV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll.v.ast"
def s0_fidelity_fnanM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll"
/-- Vellvm's observation of `fnan.ll` (as `Equiv.Examples.P3dF5.s0_fidelity_fnanObs`, the recorded run). -/
def s0_fidelity_fnanObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF5_s0_fidelity_fnan : Equiv.Fragment.InF5 s0_fidelity_fnanP := by decide +kernel
theorem not_inF4fr_s0_fidelity_fnan : ¬ Equiv.Fragment.InF4fr s0_fidelity_fnanP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_fnan : lower s0_fidelity_fnanP = s0_fidelity_fnanV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_fnanP, s0_fidelity_fnanV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_s0_fidelity_fnan : CorrP s0_fidelity_fnanP s0_fidelity_fnanM :=
  ⟨lower_s0_fidelity_fnan ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_s0_fidelity_fnan : FileOk "fnan.ll" := by unfold FileOk; decide +kernel

theorem start_s0_fidelity_fnan : startL s0_fidelity_fnanM "fnan.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_fidelity_fnanM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_fidelity_fnan : ObsV (runV s0_fidelity_fnanP) s0_fidelity_fnanObs := by
  unfold runV s0_fidelity_fnanObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_fidelity_fnanP] []))) = s0_fidelity_fnanV from lower_s0_fidelity_fnan, s0_fidelity_fnanV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `fnan.ll`'s Vellvm observation is not `i32 1`. -/
theorem not_obs_s0_fidelity_fnan_1 : ¬ ObsV (runV s0_fidelity_fnanP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  intro h
  have := ObsV.unique obs_s0_fidelity_fnan h
  unfold s0_fidelity_fnanObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_s0_fidelity_fnan : Equiv.Corr.scalarParamsD5 s0_fidelity_fnanP = true := by decide +kernel

theorem argc_s0_fidelity_fnan : GlueF3.ArgcFileOk s0_fidelity_fnanM "fnan.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := s0_fidelity_fnanM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `s0_fidelity_fnan`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_s0_fidelity_fnan : GlueF4.RunHypF4 s0_fidelity_fnanP :=
  GlueF5.runHypF4_callFree (by rw [lower_s0_fidelity_fnan]; decide +kernel) (by rw [lower_s0_fidelity_fnan]; decide +kernel)

/-- **`fnan.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_fidelity_fnan (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_fidelity_fnanObs (ObsL (runL s0_fidelity_fnanM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_s0_fidelity_fnan scalarParams_s0_fidelity_fnan corrP_s0_fidelity_fnan fileOk_s0_fidelity_fnan argc_s0_fidelity_fnan runHyp_s0_fidelity_fnan) start_s0_fidelity_fnan obs_s0_fidelity_fnan

/-! ## `third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll` (F5) -/

def v_llvm_arith_float_subnormal_floatP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll.v.ast"
def v_llvm_arith_float_subnormal_floatV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll.v.ast"
def v_llvm_arith_float_subnormal_floatM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll"
/-- Vellvm's observation of `subnormal_float.ll` (as `Equiv.Examples.P3dF5.v_llvm_arith_float_subnormal_floatObs`, the recorded run). -/
def v_llvm_arith_float_subnormal_floatObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF5_v_llvm_arith_float_subnormal_float : Equiv.Fragment.InF5 v_llvm_arith_float_subnormal_floatP := by decide +kernel
theorem not_inF4fr_v_llvm_arith_float_subnormal_float : ¬ Equiv.Fragment.InF4fr v_llvm_arith_float_subnormal_floatP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_float_subnormal_float : lower v_llvm_arith_float_subnormal_floatP = v_llvm_arith_float_subnormal_floatV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_float_subnormal_floatP, v_llvm_arith_float_subnormal_floatV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_v_llvm_arith_float_subnormal_float : CorrP v_llvm_arith_float_subnormal_floatP v_llvm_arith_float_subnormal_floatM :=
  ⟨lower_v_llvm_arith_float_subnormal_float ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_v_llvm_arith_float_subnormal_float : FileOk "subnormal_float.ll" := by unfold FileOk; decide +kernel

theorem start_v_llvm_arith_float_subnormal_float : startL v_llvm_arith_float_subnormal_floatM "subnormal_float.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := v_llvm_arith_float_subnormal_floatM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_v_llvm_arith_float_subnormal_float : ObsV (runV v_llvm_arith_float_subnormal_floatP) v_llvm_arith_float_subnormal_floatObs := by
  unfold runV v_llvm_arith_float_subnormal_floatObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [v_llvm_arith_float_subnormal_floatP] []))) = v_llvm_arith_float_subnormal_floatV from lower_v_llvm_arith_float_subnormal_float, v_llvm_arith_float_subnormal_floatV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `subnormal_float.ll`'s Vellvm observation is not `i32 1`. -/
theorem not_obs_v_llvm_arith_float_subnormal_float_1 : ¬ ObsV (runV v_llvm_arith_float_subnormal_floatP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  intro h
  have := ObsV.unique obs_v_llvm_arith_float_subnormal_float h
  unfold v_llvm_arith_float_subnormal_floatObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_v_llvm_arith_float_subnormal_float : Equiv.Corr.scalarParamsD5 v_llvm_arith_float_subnormal_floatP = true := by decide +kernel

theorem argc_v_llvm_arith_float_subnormal_float : GlueF3.ArgcFileOk v_llvm_arith_float_subnormal_floatM "subnormal_float.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := v_llvm_arith_float_subnormal_floatM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `v_llvm_arith_float_subnormal_float`'s run hypotheses: no call and no memory instruction (`GlueF5.runHypF4_callFree`). -/
theorem runHyp_v_llvm_arith_float_subnormal_float : GlueF4.RunHypF4 v_llvm_arith_float_subnormal_floatP :=
  GlueF5.runHypF4_callFree (by rw [lower_v_llvm_arith_float_subnormal_float]; decide +kernel) (by rw [lower_v_llvm_arith_float_subnormal_float]; decide +kernel)

/-- **`subnormal_float.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_v_llvm_arith_float_subnormal_float (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) v_llvm_arith_float_subnormal_floatObs (ObsL (runL v_llvm_arith_float_subnormal_floatM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_v_llvm_arith_float_subnormal_float scalarParams_v_llvm_arith_float_subnormal_float corrP_v_llvm_arith_float_subnormal_float fileOk_v_llvm_arith_float_subnormal_float argc_v_llvm_arith_float_subnormal_float runHyp_v_llvm_arith_float_subnormal_float) start_v_llvm_arith_float_subnormal_float obs_v_llvm_arith_float_subnormal_float

/-! ## `data/p3d-programs/F6/null_int.ll` (F6) -/

def F6_null_intP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F6/null_int.ll.v.ast"
def F6_null_intV : VProg := vellvm_prog% "data/p3d-programs/F6/null_int.ll.v.ast"
def F6_null_intM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F6/null_int.ll"
/-- Vellvm's observation of `null_int.ll` (as `Equiv.Examples.P3dF6.F6_null_intObs`, the recorded run). -/
def F6_null_intObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

theorem inF6_F6_null_int : Equiv.Fragment.InF6 F6_null_intP := by decide +kernel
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

theorem fileOk_F6_null_int : FileOk "null_int.ll" := by unfold FileOk; decide +kernel

theorem start_F6_null_int : startL F6_null_intM "null_int.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F6_null_intM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F6_null_int : ObsV (runV F6_null_intP) F6_null_intObs := by
  unfold runV F6_null_intObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F6_null_intP] []))) = F6_null_intV from lower_F6_null_int, F6_null_intV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `null_int.ll`'s Vellvm observation is not `i32 2`. -/
theorem not_obs_F6_null_int_2 : ¬ ObsV (runV F6_null_intP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))) := by
  intro h
  have := ObsV.unique obs_F6_null_int h
  unfold F6_null_intObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`null_int.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F6_null_int (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F6_null_intObs (ObsL (runL F6_null_intM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_F6_null_int corrP_F6_null_int fileOk_F6_null_int) start_F6_null_int obs_F6_null_int

/-! ## `data/p3d-programs/F6/ptr_icmp.ll` (F6) -/

def F6_ptr_icmpP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F6/ptr_icmp.ll.v.ast"
def F6_ptr_icmpV : VProg := vellvm_prog% "data/p3d-programs/F6/ptr_icmp.ll.v.ast"
def F6_ptr_icmpM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F6/ptr_icmp.ll"
/-- Vellvm's observation of `ptr_icmp.ll` (as `Equiv.Examples.P3dF6.F6_ptr_icmpObs`, the recorded run). -/
def F6_ptr_icmpObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))

theorem inF6_F6_ptr_icmp : Equiv.Fragment.InF6 F6_ptr_icmpP := by decide +kernel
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

theorem fileOk_F6_ptr_icmp : FileOk "ptr_icmp.ll" := by unfold FileOk; decide +kernel

theorem start_F6_ptr_icmp : startL F6_ptr_icmpM "ptr_icmp.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F6_ptr_icmpM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F6_ptr_icmp : ObsV (runV F6_ptr_icmpP) F6_ptr_icmpObs := by
  unfold runV F6_ptr_icmpObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F6_ptr_icmpP] []))) = F6_ptr_icmpV from lower_F6_ptr_icmp, F6_ptr_icmpV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `ptr_icmp.ll`'s Vellvm observation is not `i32 4`. -/
theorem not_obs_F6_ptr_icmp_4 : ¬ ObsV (runV F6_ptr_icmpP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4)))) := by
  intro h
  have := ObsV.unique obs_F6_ptr_icmp h
  unfold F6_ptr_icmpObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`ptr_icmp.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F6_ptr_icmp (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F6_ptr_icmpObs (ObsL (runL F6_ptr_icmpM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_F6_ptr_icmp corrP_F6_ptr_icmp fileOk_F6_ptr_icmp) start_F6_ptr_icmp obs_F6_ptr_icmp

/-! ## `data/p3d-programs/F6/ptrdiff.ll` (F6) -/

def F6_ptrdiffP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F6/ptrdiff.ll.v.ast"
def F6_ptrdiffV : VProg := vellvm_prog% "data/p3d-programs/F6/ptrdiff.ll.v.ast"
def F6_ptrdiffM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F6/ptrdiff.ll"
/-- Vellvm's observation of `ptrdiff.ll` (as `Equiv.Examples.P3dF6.F6_ptrdiffObs`, the recorded run). -/
def F6_ptrdiffObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 24)))

theorem inF6_F6_ptrdiff : Equiv.Fragment.InF6 F6_ptrdiffP := by decide +kernel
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

theorem fileOk_F6_ptrdiff : FileOk "ptrdiff.ll" := by unfold FileOk; decide +kernel

theorem start_F6_ptrdiff : startL F6_ptrdiffM "ptrdiff.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F6_ptrdiffM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F6_ptrdiff : ObsV (runV F6_ptrdiffP) F6_ptrdiffObs := by
  unfold runV F6_ptrdiffObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F6_ptrdiffP] []))) = F6_ptrdiffV from lower_F6_ptrdiff, F6_ptrdiffV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `ptrdiff.ll`'s Vellvm observation is not `i32 25`. -/
theorem not_obs_F6_ptrdiff_25 : ¬ ObsV (runV F6_ptrdiffP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 25)))) := by
  intro h
  have := ObsV.unique obs_F6_ptrdiff h
  unfold F6_ptrdiffObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`ptrdiff.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_F6_ptrdiff (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) F6_ptrdiffObs (ObsL (runL F6_ptrdiffM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_F6_ptrdiff corrP_F6_ptrdiff fileOk_F6_ptrdiff) start_F6_ptrdiff obs_F6_ptrdiff

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll` (F6) -/

def s0_fidelity_ptr_agg_intP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll.v.ast"
def s0_fidelity_ptr_agg_intV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll.v.ast"
def s0_fidelity_ptr_agg_intM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll"
/-- Vellvm's observation of `ptr_agg_int.ll` (as `Equiv.Examples.P3dF6.s0_fidelity_ptr_agg_intObs`, the recorded run). -/
def s0_fidelity_ptr_agg_intObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

theorem inF6_s0_fidelity_ptr_agg_int : Equiv.Fragment.InF6 s0_fidelity_ptr_agg_intP := by decide +kernel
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

theorem fileOk_s0_fidelity_ptr_agg_int : FileOk "ptr_agg_int.ll" := by unfold FileOk; decide +kernel

theorem start_s0_fidelity_ptr_agg_int : startL s0_fidelity_ptr_agg_intM "ptr_agg_int.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_fidelity_ptr_agg_intM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_fidelity_ptr_agg_int : ObsV (runV s0_fidelity_ptr_agg_intP) s0_fidelity_ptr_agg_intObs := by
  unfold runV s0_fidelity_ptr_agg_intObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_fidelity_ptr_agg_intP] []))) = s0_fidelity_ptr_agg_intV from lower_s0_fidelity_ptr_agg_int, s0_fidelity_ptr_agg_intV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `ptr_agg_int.ll`'s Vellvm observation is not `i32 2`. -/
theorem not_obs_s0_fidelity_ptr_agg_int_2 : ¬ ObsV (runV s0_fidelity_ptr_agg_intP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))) := by
  intro h
  have := ObsV.unique obs_s0_fidelity_ptr_agg_int h
  unfold s0_fidelity_ptr_agg_intObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`ptr_agg_int.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_fidelity_ptr_agg_int (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_fidelity_ptr_agg_intObs (ObsL (runL s0_fidelity_ptr_agg_intM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_fidelity_ptr_agg_int corrP_s0_fidelity_ptr_agg_int fileOk_s0_fidelity_ptr_agg_int) start_s0_fidelity_ptr_agg_int obs_s0_fidelity_ptr_agg_int

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll` (F6), D-0020 -/

def s0_fidelity_ptraddrP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
def s0_fidelity_ptraddrV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
def s0_fidelity_ptraddrM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll"
/-- Vellvm's observation of `ptraddr.ll` (as `Equiv.Examples.P3dF6.s0_fidelity_ptraddrObs`, the recorded run). -/
def s0_fidelity_ptraddrObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 44)))

theorem inF6_s0_fidelity_ptraddr : Equiv.Fragment.InF6 s0_fidelity_ptraddrP := by decide +kernel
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

theorem fileOk_s0_fidelity_ptraddr : FileOk "ptraddr.ll" := by unfold FileOk; decide +kernel

theorem start_s0_fidelity_ptraddr : startL s0_fidelity_ptraddrM "ptraddr.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_fidelity_ptraddrM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_fidelity_ptraddr : ObsV (runV s0_fidelity_ptraddrP) s0_fidelity_ptraddrObs := by
  unfold runV s0_fidelity_ptraddrObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_fidelity_ptraddrP] []))) = s0_fidelity_ptraddrV from lower_s0_fidelity_ptraddr, s0_fidelity_ptraddrV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `ptraddr.ll`'s Vellvm observation is not `i32 45`. -/
theorem not_obs_s0_fidelity_ptraddr_45 : ¬ ObsV (runV s0_fidelity_ptraddrP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 45)))) := by
  intro h
  have := ObsV.unique obs_s0_fidelity_ptraddr h
  unfold s0_fidelity_ptraddrObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`ptraddr.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation.
D-0020 (both-allowed: an `alloca`'s address is the implementation's choice, LangRef
c46feed:12304-12309) governs this pair: Vellvm returns 44, LLVM2Lean's det run 48. Its
allowed-outcome form is E3, as `F6Hyp` states; D-0020 records E3 reached at the oracle list
`[0,0,44]` (`Equiv.Differences.D0020.D0020_e3`, on the same program). -/
theorem agree_s0_fidelity_ptraddr (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_fidelity_ptraddrObs (ObsL (runL s0_fidelity_ptraddrM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_fidelity_ptraddr corrP_s0_fidelity_ptraddr fileOk_s0_fidelity_ptraddr) start_s0_fidelity_ptraddr obs_s0_fidelity_ptraddr

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll` (F6) -/

def s0_provenance_prv_gep_inbounds_oobP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll.v.ast"
def s0_provenance_prv_gep_inbounds_oobV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll.v.ast"
def s0_provenance_prv_gep_inbounds_oobM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll"
/-- Vellvm's observation of `prv_gep_inbounds_oob.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobObs`, the recorded run). -/
def s0_provenance_prv_gep_inbounds_oobObs : Obs dvalue := .fin {} .ub

theorem inF6_s0_provenance_prv_gep_inbounds_oob : Equiv.Fragment.InF6 s0_provenance_prv_gep_inbounds_oobP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_gep_inbounds_oob : FileOk "prv_gep_inbounds_oob.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_gep_inbounds_oob : startL s0_provenance_prv_gep_inbounds_oobM "prv_gep_inbounds_oob.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_gep_inbounds_oobM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_gep_inbounds_oob : ObsV (runV s0_provenance_prv_gep_inbounds_oobP) s0_provenance_prv_gep_inbounds_oobObs := by
  unfold runV s0_provenance_prv_gep_inbounds_oobObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_gep_inbounds_oobP] []))) = s0_provenance_prv_gep_inbounds_oobV from lower_s0_provenance_prv_gep_inbounds_oob, s0_provenance_prv_gep_inbounds_oobV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_gep_inbounds_oob.ll` does not return `i32 0` in Vellvm (it is UB). -/
theorem not_obs_s0_provenance_prv_gep_inbounds_oob_ret0 : ¬ ObsV (runV s0_provenance_prv_gep_inbounds_oobP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_gep_inbounds_oob h
  unfold s0_provenance_prv_gep_inbounds_oobObs at this
  injection this with _ he
  cases he

/-- **`prv_gep_inbounds_oob.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_gep_inbounds_oob (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_gep_inbounds_oobObs (ObsL (runL s0_provenance_prv_gep_inbounds_oobM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_gep_inbounds_oob corrP_s0_provenance_prv_gep_inbounds_oob fileOk_s0_provenance_prv_gep_inbounds_oob) start_s0_provenance_prv_gep_inbounds_oob obs_s0_provenance_prv_gep_inbounds_oob

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll` (F6) -/

def s0_provenance_prv_gep_inbounds_soleP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll.v.ast"
def s0_provenance_prv_gep_inbounds_soleV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll.v.ast"
def s0_provenance_prv_gep_inbounds_soleM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll"
/-- Vellvm's observation of `prv_gep_inbounds_sole.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_soleObs`, the recorded run). -/
def s0_provenance_prv_gep_inbounds_soleObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))

theorem inF6_s0_provenance_prv_gep_inbounds_sole : Equiv.Fragment.InF6 s0_provenance_prv_gep_inbounds_soleP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_gep_inbounds_sole : FileOk "prv_gep_inbounds_sole.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_gep_inbounds_sole : startL s0_provenance_prv_gep_inbounds_soleM "prv_gep_inbounds_sole.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_gep_inbounds_soleM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_gep_inbounds_sole : ObsV (runV s0_provenance_prv_gep_inbounds_soleP) s0_provenance_prv_gep_inbounds_soleObs := by
  unfold runV s0_provenance_prv_gep_inbounds_soleObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_gep_inbounds_soleP] []))) = s0_provenance_prv_gep_inbounds_soleV from lower_s0_provenance_prv_gep_inbounds_sole, s0_provenance_prv_gep_inbounds_soleV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_gep_inbounds_sole.ll`'s Vellvm observation is not `i32 12`. -/
theorem not_obs_s0_provenance_prv_gep_inbounds_sole_12 : ¬ ObsV (runV s0_provenance_prv_gep_inbounds_soleP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 12)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_gep_inbounds_sole h
  unfold s0_provenance_prv_gep_inbounds_soleObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`prv_gep_inbounds_sole.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_gep_inbounds_sole (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_gep_inbounds_soleObs (ObsL (runL s0_provenance_prv_gep_inbounds_soleM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_gep_inbounds_sole corrP_s0_provenance_prv_gep_inbounds_sole fileOk_s0_provenance_prv_gep_inbounds_sole) start_s0_provenance_prv_gep_inbounds_sole obs_s0_provenance_prv_gep_inbounds_sole

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll` (F6) -/

def s0_provenance_prv_misalignedP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll.v.ast"
def s0_provenance_prv_misalignedV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll.v.ast"
def s0_provenance_prv_misalignedM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll"
/-- Vellvm's observation of `prv_misaligned.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_misalignedObs`, the recorded run). -/
def s0_provenance_prv_misalignedObs : Obs dvalue := .fin {} .ub

theorem inF6_s0_provenance_prv_misaligned : Equiv.Fragment.InF6 s0_provenance_prv_misalignedP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_misaligned : FileOk "prv_misaligned.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_misaligned : startL s0_provenance_prv_misalignedM "prv_misaligned.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_misalignedM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_misaligned : ObsV (runV s0_provenance_prv_misalignedP) s0_provenance_prv_misalignedObs := by
  unfold runV s0_provenance_prv_misalignedObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_misalignedP] []))) = s0_provenance_prv_misalignedV from lower_s0_provenance_prv_misaligned, s0_provenance_prv_misalignedV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_misaligned.ll` does not return `i32 0` in Vellvm (it is UB). -/
theorem not_obs_s0_provenance_prv_misaligned_ret0 : ¬ ObsV (runV s0_provenance_prv_misalignedP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_misaligned h
  unfold s0_provenance_prv_misalignedObs at this
  injection this with _ he
  cases he

/-- **`prv_misaligned.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_misaligned (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_misalignedObs (ObsL (runL s0_provenance_prv_misalignedM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_misaligned corrP_s0_provenance_prv_misaligned fileOk_s0_provenance_prv_misaligned) start_s0_provenance_prv_misaligned obs_s0_provenance_prv_misaligned

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll` (F6) -/

def s0_provenance_prv_oob_insideP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll.v.ast"
def s0_provenance_prv_oob_insideV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll.v.ast"
def s0_provenance_prv_oob_insideM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll"
/-- Vellvm's observation of `prv_oob_inside.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_oob_insideObs`, the recorded run). -/
def s0_provenance_prv_oob_insideObs : Obs dvalue := .fin {} .ub

theorem inF6_s0_provenance_prv_oob_inside : Equiv.Fragment.InF6 s0_provenance_prv_oob_insideP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_oob_inside : FileOk "prv_oob_inside.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_oob_inside : startL s0_provenance_prv_oob_insideM "prv_oob_inside.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_oob_insideM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_oob_inside : ObsV (runV s0_provenance_prv_oob_insideP) s0_provenance_prv_oob_insideObs := by
  unfold runV s0_provenance_prv_oob_insideObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_oob_insideP] []))) = s0_provenance_prv_oob_insideV from lower_s0_provenance_prv_oob_inside, s0_provenance_prv_oob_insideV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_oob_inside.ll` does not return `i32 0` in Vellvm (it is UB). -/
theorem not_obs_s0_provenance_prv_oob_inside_ret0 : ¬ ObsV (runV s0_provenance_prv_oob_insideP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_oob_inside h
  unfold s0_provenance_prv_oob_insideObs at this
  injection this with _ he
  cases he

/-- **`prv_oob_inside.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_oob_inside (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_oob_insideObs (ObsL (runL s0_provenance_prv_oob_insideM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_oob_inside corrP_s0_provenance_prv_oob_inside fileOk_s0_provenance_prv_oob_inside) start_s0_provenance_prv_oob_inside obs_s0_provenance_prv_oob_inside

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll` (F6) -/

def s0_provenance_prv_roundtrip_offsetP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll.v.ast"
def s0_provenance_prv_roundtrip_offsetV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll.v.ast"
def s0_provenance_prv_roundtrip_offsetM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll"
/-- Vellvm's observation of `prv_roundtrip_offset.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_roundtrip_offsetObs`, the recorded run). -/
def s0_provenance_prv_roundtrip_offsetObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))

theorem inF6_s0_provenance_prv_roundtrip_offset : Equiv.Fragment.InF6 s0_provenance_prv_roundtrip_offsetP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_roundtrip_offset : FileOk "prv_roundtrip_offset.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_roundtrip_offset : startL s0_provenance_prv_roundtrip_offsetM "prv_roundtrip_offset.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_roundtrip_offsetM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_roundtrip_offset : ObsV (runV s0_provenance_prv_roundtrip_offsetP) s0_provenance_prv_roundtrip_offsetObs := by
  unfold runV s0_provenance_prv_roundtrip_offsetObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_roundtrip_offsetP] []))) = s0_provenance_prv_roundtrip_offsetV from lower_s0_provenance_prv_roundtrip_offset, s0_provenance_prv_roundtrip_offsetV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_roundtrip_offset.ll`'s Vellvm observation is not `i32 8`. -/
theorem not_obs_s0_provenance_prv_roundtrip_offset_8 : ¬ ObsV (runV s0_provenance_prv_roundtrip_offsetP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_roundtrip_offset h
  unfold s0_provenance_prv_roundtrip_offsetObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`prv_roundtrip_offset.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_roundtrip_offset (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_roundtrip_offsetObs (ObsL (runL s0_provenance_prv_roundtrip_offsetM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_roundtrip_offset corrP_s0_provenance_prv_roundtrip_offset fileOk_s0_provenance_prv_roundtrip_offset) start_s0_provenance_prv_roundtrip_offset obs_s0_provenance_prv_roundtrip_offset

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll` (F6fr only) -/

def s0_provenance_prv_slice_opsP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll.v.ast"
def s0_provenance_prv_slice_opsV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll.v.ast"
def s0_provenance_prv_slice_opsM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll"
/-- Vellvm's observation of `prv_slice_ops.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_slice_opsObs`, the recorded run). -/
def s0_provenance_prv_slice_opsObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 35)))

theorem inF6fr_s0_provenance_prv_slice_ops : Equiv.Fragment.InF6fr s0_provenance_prv_slice_opsP := by decide +kernel
theorem not_inF6_s0_provenance_prv_slice_ops : ¬ Equiv.Fragment.InF6 s0_provenance_prv_slice_opsP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_slice_ops : FileOk "prv_slice_ops.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_slice_ops : startL s0_provenance_prv_slice_opsM "prv_slice_ops.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_slice_opsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_slice_ops : ObsV (runV s0_provenance_prv_slice_opsP) s0_provenance_prv_slice_opsObs := by
  unfold runV s0_provenance_prv_slice_opsObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_slice_opsP] []))) = s0_provenance_prv_slice_opsV from lower_s0_provenance_prv_slice_ops, s0_provenance_prv_slice_opsV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Handlers.Draw.handle_draw, Equiv.Sim.VFreeze.denote_freeze_poison,
    Vellvm.Semantics.InterpretationStack.fused_draw, Vellvm.Semantics.LLVMEvents.EOU_to_itree,
    Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i,
    Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
    Vellvm.Semantics.Operations.Freeze.freeze_base, Vellvm.Semantics.LLVMEvents.draw, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_slice_ops.ll`'s Vellvm observation is not `i32 36`. -/
theorem not_obs_s0_provenance_prv_slice_ops_36 : ¬ ObsV (runV s0_provenance_prv_slice_opsP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 36)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_slice_ops h
  unfold s0_provenance_prv_slice_opsObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`prv_slice_ops.ll` once the F6fr statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_slice_ops (h : F6frHyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_slice_opsObs (ObsL (runL s0_provenance_prv_slice_opsM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6fr_s0_provenance_prv_slice_ops corrP_s0_provenance_prv_slice_ops fileOk_s0_provenance_prv_slice_ops) start_s0_provenance_prv_slice_ops obs_s0_provenance_prv_slice_ops

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll` (F6) -/

def s0_provenance_prv_taggedP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll.v.ast"
def s0_provenance_prv_taggedV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll.v.ast"
def s0_provenance_prv_taggedM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll"
/-- Vellvm's observation of `prv_tagged.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_taggedObs`, the recorded run). -/
def s0_provenance_prv_taggedObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 102)))

theorem inF6_s0_provenance_prv_tagged : Equiv.Fragment.InF6 s0_provenance_prv_taggedP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_tagged : FileOk "prv_tagged.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_tagged : startL s0_provenance_prv_taggedM "prv_tagged.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_taggedM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_tagged : ObsV (runV s0_provenance_prv_taggedP) s0_provenance_prv_taggedObs := by
  unfold runV s0_provenance_prv_taggedObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_taggedP] []))) = s0_provenance_prv_taggedV from lower_s0_provenance_prv_tagged, s0_provenance_prv_taggedV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_tagged.ll`'s Vellvm observation is not `i32 103`. -/
theorem not_obs_s0_provenance_prv_tagged_103 : ¬ ObsV (runV s0_provenance_prv_taggedP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 103)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_tagged h
  unfold s0_provenance_prv_taggedObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`prv_tagged.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_tagged (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_taggedObs (ObsL (runL s0_provenance_prv_taggedM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_tagged corrP_s0_provenance_prv_tagged fileOk_s0_provenance_prv_tagged) start_s0_provenance_prv_tagged obs_s0_provenance_prv_tagged

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll` (F6) -/

def s0_provenance_prv_transitiveP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll.v.ast"
def s0_provenance_prv_transitiveV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll.v.ast"
def s0_provenance_prv_transitiveM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll"
/-- Vellvm's observation of `prv_transitive.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_transitiveObs`, the recorded run). -/
def s0_provenance_prv_transitiveObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 33)))

theorem inF6_s0_provenance_prv_transitive : Equiv.Fragment.InF6 s0_provenance_prv_transitiveP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_transitive : FileOk "prv_transitive.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_transitive : startL s0_provenance_prv_transitiveM "prv_transitive.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_transitiveM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_transitive : ObsV (runV s0_provenance_prv_transitiveP) s0_provenance_prv_transitiveObs := by
  unfold runV s0_provenance_prv_transitiveObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_transitiveP] []))) = s0_provenance_prv_transitiveV from lower_s0_provenance_prv_transitive, s0_provenance_prv_transitiveV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_transitive.ll`'s Vellvm observation is not `i32 34`. -/
theorem not_obs_s0_provenance_prv_transitive_34 : ¬ ObsV (runV s0_provenance_prv_transitiveP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 34)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_transitive h
  unfold s0_provenance_prv_transitiveObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`prv_transitive.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_transitive (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_transitiveObs (ObsL (runL s0_provenance_prv_transitiveM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_transitive corrP_s0_provenance_prv_transitive fileOk_s0_provenance_prv_transitive) start_s0_provenance_prv_transitive obs_s0_provenance_prv_transitive

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll` (F6) -/

def s0_provenance_prv_two_contribP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll.v.ast"
def s0_provenance_prv_two_contribV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll.v.ast"
def s0_provenance_prv_two_contribM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll"
/-- Vellvm's observation of `prv_two_contrib.ll` (as `Equiv.Examples.P3dF6.s0_provenance_prv_two_contribObs`, the recorded run). -/
def s0_provenance_prv_two_contribObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))

theorem inF6_s0_provenance_prv_two_contrib : Equiv.Fragment.InF6 s0_provenance_prv_two_contribP := by decide +kernel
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

theorem fileOk_s0_provenance_prv_two_contrib : FileOk "prv_two_contrib.ll" := by unfold FileOk; decide +kernel

theorem start_s0_provenance_prv_two_contrib : startL s0_provenance_prv_two_contribM "prv_two_contrib.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_provenance_prv_two_contribM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_provenance_prv_two_contrib : ObsV (runV s0_provenance_prv_two_contribP) s0_provenance_prv_two_contribObs := by
  unfold runV s0_provenance_prv_two_contribObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_provenance_prv_two_contribP] []))) = s0_provenance_prv_two_contribV from lower_s0_provenance_prv_two_contrib, s0_provenance_prv_two_contribV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `prv_two_contrib.ll`'s Vellvm observation is not `i32 12`. -/
theorem not_obs_s0_provenance_prv_two_contrib_12 : ¬ ObsV (runV s0_provenance_prv_two_contribP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 12)))) := by
  intro h
  have := ObsV.unique obs_s0_provenance_prv_two_contrib h
  unfold s0_provenance_prv_two_contribObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- **`prv_two_contrib.ll` once the F6 statement holds** (E3): some oracle makes LLVM2Lean's run agree with
Vellvm's observation. -/
theorem agree_s0_provenance_prv_two_contrib (h : F6Hyp) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) s0_provenance_prv_two_contribObs (ObsL (runL s0_provenance_prv_two_contribM 0 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF6_s0_provenance_prv_two_contrib corrP_s0_provenance_prv_two_contrib fileOk_s0_provenance_prv_two_contrib) start_s0_provenance_prv_two_contrib obs_s0_provenance_prv_two_contrib

end Equiv.Whole.ExamplesRunF5F6
