import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon
import Equiv.FragmentXMono
import Equiv.Whole.F4

/-!
# Corpus instances of the F4 whole-program statement

For each F4 pair, the
pieces the F4 whole-program statement needs and the conclusion it gives: `inF4_`, `not_inF3fr_`
(the pair is new at F4), `lower_`, `corrP_`, `fileOk_`, `start_` (`startL` picks `@main`), `obs_`
(Vellvm's observation, by `vstep`, including its stdout), one value mutation `not_obs_` (through
`ObsV.unique`) and `agree_X (h : F4Hyp)`.

`F4Hyp` is word for word `equiv_F4`'s statement (`Whole/F4.lean`):
`InF4 p → Corr.scalarParamsD p = true → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file →
GlueF4.RunHypF4 p → E1ok ι p m file`. The notion is `E1ok`: E1 at the `LibOk` oracles only
(D-0047: LLVM2Lean's `malloc` may return null and its output may fail, Vellvm's never do), so each
`agree_X` holds at every oracle `o` with `LibOk XM file o`, and at `Orc.zero` in particular
(`agree_X_zero`, through `libOk_zero`). `scalarParamsD` is discharged per pair (`scalarParams_X`,
by `decide +kernel`), and `ArgcFileOk` too (`argc_X`: every `@main` here is `i32 main()`, so
`argcFileOk_of_main0`). `RunHypF4` (`RunF3On4`, `NoConstWrite`, `MallocBound` and
`PutsDefined`, each over the positions `Reach4` of Vellvm's run) is a run hypothesis, so each
`agree_X` takes it as `hrun`.
Every pair is in F4 itself; there is no F4fr-only pair. The out-of-F4 mutation `calloc.ll`
(`not_inF4_F4_mut_calloc`, last section) fails the wrapper's first premise.
`global_oob.ll`'s load is out of its global's bounds and is UB on both sides; it is the boundary
case for `RunHypF3`'s `AccessInRange`, and stays out of the generic discharge.

Pairs (12): global_array (i32 50), global_const (11), global_counter (10), global_oob (UB),
global_ptrarg (42), global_rw (15), global_struct (108), global_vec (8), putchar ("OK\n", 3),
puts ("hi\n", 0), puts_local ("one\ntwo\n", 2) and the corpus program `stage0/fidelity/putscall.ll`
("hi\n", 0). Each observation is the recorded Vellvm run (the TSV's obs column,
`Equiv.Examples.P3dF4`), output included.

`vstep` runs the globals' initialisers and the library functions as they are: `_LIBRARIES`
and the filter selecting the declared ones, `puts_denotation` (its `ITree.iter` over the string's
bytes), `putchar_denotation` (its `Pos.eq_dec 32 32` width check, `pos_eq_dec_self`) and
`io_stdout`. The `IO_stdout` node is observed by `ObsV_Vis_stdout`. `vagg`, the `t2d_*` lemmas,
`pos_eq_dec_self`, `ObsV_Vis_stdout` and `EOU_map_ret` are in `ExamplesRunCommon`. No `native_decide`, and
no `vellvm -i` hypothesis: every observation is proved.
-/

namespace Equiv.Whole.ExamplesRunF4

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open Equiv.Whole.ExamplesRunF1 (agree_of_E1)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.pos_eq_dec_self
open Equiv.Whole.ExamplesRunCommon (pos_eq_dec_self)
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-- The F4 whole-program statement, word for word `equiv_F4`'s (`Whole/F4.lean`), as a hypothesis. -/
abbrev F4Hyp : Prop := ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF4 p →
  Equiv.Corr.scalarParamsD p = true → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file →
  GlueF4.RunHypF4 p → E1ok ι p m file

/-- `equiv_F4` is a proof of `F4Hyp` (3 standard axioms). -/
theorem f4Hyp_of_equiv_F4 : F4Hyp := fun ι p m file => equiv_F4 ι p m file

/-- `E1ok` at a known start and observation gives the agreement at each `LibOk` oracle. -/
theorem agree_of_E1ok {ι : PtrMap} {p m file f args oV} (hE : E1ok ι p m file)
    (hs : startL m file = some (f, args)) (hV : ObsV (runV p) oV) (o : FVM.Orc)
    (ho : LibOk m file o) :
    Agree (RetRel ι) oV (ObsL (runL m f args o)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ := hE
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique hV hV']; exact hA o ho


/-! ## `data/p3d-programs/F4/global_array.ll` -/

def F4_global_arrayP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_array.ll.v.ast"
def F4_global_arrayV : VProg := vellvm_prog% "data/p3d-programs/F4/global_array.ll.v.ast"
def F4_global_arrayM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_array.ll"
/-- Vellvm's observation of `global_array.ll` (as `Equiv.Examples.P3dF4.F4_global_arrayObs`, the recorded run). -/
def F4_global_arrayObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 50)))

theorem inF4_F4_global_array : Equiv.Fragment.InF4 F4_global_arrayP := by decide +kernel
theorem not_inF3fr_F4_global_array : ¬ Equiv.Fragment.InF3fr F4_global_arrayP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_array : lower F4_global_arrayP = F4_global_arrayV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_arrayP, F4_global_arrayV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_array : CorrP F4_global_arrayP F4_global_arrayM :=
  ⟨lower_F4_global_array ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_array : FileOk "global_array.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_array : startL F4_global_arrayM "global_array.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_arrayM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_array : GlueF3.ArgcFileOk F4_global_arrayM "global_array.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_global_arrayM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_array : ObsV (runV F4_global_arrayP) F4_global_arrayObs := by
  unfold runV F4_global_arrayObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_arrayP] []))) = F4_global_arrayV from lower_F4_global_array, F4_global_arrayV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_array.ll`'s Vellvm observation is not `i32 51`. -/
theorem not_obs_F4_global_array_51 : ¬ ObsV (runV F4_global_arrayP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 51)))) := by
  intro h
  have := ObsV.unique obs_F4_global_array h
  unfold F4_global_arrayObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_global_array : Equiv.Corr.scalarParamsD F4_global_arrayP = true := by decide +kernel

/-- **`global_array.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_global_array (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_arrayP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_arrayM "global_array.ll" o) :
    Agree (RetRel ι) F4_global_arrayObs (ObsL (runL F4_global_arrayM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_array scalarParams_F4_global_array corrP_F4_global_array fileOk_F4_global_array argc_F4_global_array hrun) start_F4_global_array
    obs_F4_global_array o ho

/-- `agree_F4_global_array` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_global_array_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_arrayP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_arrayObs (ObsL (runL F4_global_arrayM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_array h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/global_const.ll` -/

def F4_global_constP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_const.ll.v.ast"
def F4_global_constV : VProg := vellvm_prog% "data/p3d-programs/F4/global_const.ll.v.ast"
def F4_global_constM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_const.ll"
/-- Vellvm's observation of `global_const.ll` (as `Equiv.Examples.P3dF4.F4_global_constObs`, the recorded run). -/
def F4_global_constObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))

theorem inF4_F4_global_const : Equiv.Fragment.InF4 F4_global_constP := by decide +kernel
theorem not_inF3fr_F4_global_const : ¬ Equiv.Fragment.InF3fr F4_global_constP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_const : lower F4_global_constP = F4_global_constV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_constP, F4_global_constV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_const : CorrP F4_global_constP F4_global_constM :=
  ⟨lower_F4_global_const ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_const : FileOk "global_const.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_const : startL F4_global_constM "global_const.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_constM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_const : GlueF3.ArgcFileOk F4_global_constM "global_const.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_global_constM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_const : ObsV (runV F4_global_constP) F4_global_constObs := by
  unfold runV F4_global_constObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_constP] []))) = F4_global_constV from lower_F4_global_const, F4_global_constV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_const.ll`'s Vellvm observation is not `i32 12`. -/
theorem not_obs_F4_global_const_12 : ¬ ObsV (runV F4_global_constP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 12)))) := by
  intro h
  have := ObsV.unique obs_F4_global_const h
  unfold F4_global_constObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_global_const : Equiv.Corr.scalarParamsD F4_global_constP = true := by decide +kernel

/-- **`global_const.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_global_const (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_constP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_constM "global_const.ll" o) :
    Agree (RetRel ι) F4_global_constObs (ObsL (runL F4_global_constM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_const scalarParams_F4_global_const corrP_F4_global_const fileOk_F4_global_const argc_F4_global_const hrun) start_F4_global_const
    obs_F4_global_const o ho

/-- `agree_F4_global_const` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_global_const_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_constP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_constObs (ObsL (runL F4_global_constM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_const h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/global_counter.ll` -/

def F4_global_counterP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_counter.ll.v.ast"
def F4_global_counterV : VProg := vellvm_prog% "data/p3d-programs/F4/global_counter.ll.v.ast"
def F4_global_counterM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_counter.ll"
/-- Vellvm's observation of `global_counter.ll` (as `Equiv.Examples.P3dF4.F4_global_counterObs`, the recorded run). -/
def F4_global_counterObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 10)))

theorem inF4_F4_global_counter : Equiv.Fragment.InF4 F4_global_counterP := by decide +kernel
theorem not_inF3fr_F4_global_counter : ¬ Equiv.Fragment.InF3fr F4_global_counterP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_counter : lower F4_global_counterP = F4_global_counterV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "bump")) (callee_attrs F4_global_counterP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_global_counterP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_global_counterP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_global_counterP, F4_global_counterV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_counter : CorrP F4_global_counterP F4_global_counterM :=
  ⟨lower_F4_global_counter ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_counter : FileOk "global_counter.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_counter : startL F4_global_counterM "global_counter.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_counterM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_counter : GlueF3.ArgcFileOk F4_global_counterM "global_counter.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 1) (fn := F4_global_counterM.funcs[1]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_counter : ObsV (runV F4_global_counterP) F4_global_counterObs := by
  unfold runV F4_global_counterObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_counterP] []))) = F4_global_counterV from lower_F4_global_counter, F4_global_counterV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_counter.ll`'s Vellvm observation is not `i32 11`. -/
theorem not_obs_F4_global_counter_11 : ¬ ObsV (runV F4_global_counterP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))) := by
  intro h
  have := ObsV.unique obs_F4_global_counter h
  unfold F4_global_counterObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_global_counter : Equiv.Corr.scalarParamsD F4_global_counterP = true := by decide +kernel

/-- **`global_counter.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_global_counter (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_counterP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_counterM "global_counter.ll" o) :
    Agree (RetRel ι) F4_global_counterObs (ObsL (runL F4_global_counterM 1 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_counter scalarParams_F4_global_counter corrP_F4_global_counter fileOk_F4_global_counter argc_F4_global_counter hrun) start_F4_global_counter
    obs_F4_global_counter o ho

/-- `agree_F4_global_counter` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_global_counter_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_counterP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_counterObs (ObsL (runL F4_global_counterM 1 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_counter h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/global_oob.ll` -/

def F4_global_oobP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_oob.ll.v.ast"
def F4_global_oobV : VProg := vellvm_prog% "data/p3d-programs/F4/global_oob.ll.v.ast"
def F4_global_oobM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_oob.ll"
/-- Vellvm's observation of `global_oob.ll` (as `Equiv.Examples.P3dF4.F4_global_oobObs`, the recorded run). -/
def F4_global_oobObs : Obs dvalue := .fin {} .ub

theorem inF4_F4_global_oob : Equiv.Fragment.InF4 F4_global_oobP := by decide +kernel
theorem not_inF3fr_F4_global_oob : ¬ Equiv.Fragment.InF3fr F4_global_oobP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_oob : lower F4_global_oobP = F4_global_oobV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_oobP, F4_global_oobV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_oob : CorrP F4_global_oobP F4_global_oobM :=
  ⟨lower_F4_global_oob ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_oob : FileOk "global_oob.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_oob : startL F4_global_oobM "global_oob.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_oobM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_oob : GlueF3.ArgcFileOk F4_global_oobM "global_oob.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_global_oobM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_oob : ObsV (runV F4_global_oobP) F4_global_oobObs := by
  unfold runV F4_global_oobObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_oobP] []))) = F4_global_oobV from lower_F4_global_oob, F4_global_oobV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_oob.ll` does not return `i32 0` in Vellvm (it is UB). -/
theorem not_obs_F4_global_oob_ret0 : ¬ ObsV (runV F4_global_oobP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_F4_global_oob h
  unfold F4_global_oobObs at this
  injection this with _ he
  cases he

theorem scalarParams_F4_global_oob : Equiv.Corr.scalarParamsD F4_global_oobP = true := by decide +kernel

/-- **`global_oob.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`.

Boundary case, **not evidence**: the program's load is out of its global's bounds, so `hrun`'s
`AccessInRange` conjunct is presumably false and the theorem vacuous. It stays out of the generic
`RunHypF4` discharge; it records that the F4 statement's premises exclude this UB program. -/
theorem agree_F4_global_oob (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_oobP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_oobM "global_oob.ll" o) :
    Agree (RetRel ι) F4_global_oobObs (ObsL (runL F4_global_oobM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_oob scalarParams_F4_global_oob corrP_F4_global_oob fileOk_F4_global_oob argc_F4_global_oob hrun) start_F4_global_oob
    obs_F4_global_oob o ho

/-- `agree_F4_global_oob` at the zero oracle (`libOk_zero`); vacuous like it (boundary case, not evidence). -/
theorem agree_F4_global_oob_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_oobP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_oobObs (ObsL (runL F4_global_oobM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_oob h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/global_ptrarg.ll` -/

def F4_global_ptrargP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_ptrarg.ll.v.ast"
def F4_global_ptrargV : VProg := vellvm_prog% "data/p3d-programs/F4/global_ptrarg.ll.v.ast"
def F4_global_ptrargM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_ptrarg.ll"
/-- Vellvm's observation of `global_ptrarg.ll` (as `Equiv.Examples.P3dF4.F4_global_ptrargObs`, the recorded run). -/
def F4_global_ptrargObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))

theorem inF4_F4_global_ptrarg : Equiv.Fragment.InF4 F4_global_ptrargP := by decide +kernel
theorem not_inF3fr_F4_global_ptrarg : ¬ Equiv.Fragment.InF3fr F4_global_ptrargP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_ptrarg : lower F4_global_ptrargP = F4_global_ptrargV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_global_ptrargP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "sum")) (callee_attrs F4_global_ptrargP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_global_ptrargP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_global_ptrargP, F4_global_ptrargV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_ptrarg : CorrP F4_global_ptrargP F4_global_ptrargM :=
  ⟨lower_F4_global_ptrarg ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_ptrarg : FileOk "global_ptrarg.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_ptrarg : startL F4_global_ptrargM "global_ptrarg.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_ptrargM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_ptrarg : GlueF3.ArgcFileOk F4_global_ptrargM "global_ptrarg.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 1) (fn := F4_global_ptrargM.funcs[1]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_ptrarg : ObsV (runV F4_global_ptrargP) F4_global_ptrargObs := by
  unfold runV F4_global_ptrargObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_ptrargP] []))) = F4_global_ptrargV from lower_F4_global_ptrarg, F4_global_ptrargV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_ptrarg.ll`'s Vellvm observation is not `i32 43`. -/
theorem not_obs_F4_global_ptrarg_43 : ¬ ObsV (runV F4_global_ptrargP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 43)))) := by
  intro h
  have := ObsV.unique obs_F4_global_ptrarg h
  unfold F4_global_ptrargObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_global_ptrarg : Equiv.Corr.scalarParamsD F4_global_ptrargP = true := by decide +kernel

/-- **`global_ptrarg.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_global_ptrarg (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_ptrargP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_ptrargM "global_ptrarg.ll" o) :
    Agree (RetRel ι) F4_global_ptrargObs (ObsL (runL F4_global_ptrargM 1 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_ptrarg scalarParams_F4_global_ptrarg corrP_F4_global_ptrarg fileOk_F4_global_ptrarg argc_F4_global_ptrarg hrun) start_F4_global_ptrarg
    obs_F4_global_ptrarg o ho

/-- `agree_F4_global_ptrarg` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_global_ptrarg_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_ptrargP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_ptrargObs (ObsL (runL F4_global_ptrargM 1 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_ptrarg h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/global_rw.ll` -/

def F4_global_rwP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_rw.ll.v.ast"
def F4_global_rwV : VProg := vellvm_prog% "data/p3d-programs/F4/global_rw.ll.v.ast"
def F4_global_rwM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_rw.ll"
/-- Vellvm's observation of `global_rw.ll` (as `Equiv.Examples.P3dF4.F4_global_rwObs`, the recorded run). -/
def F4_global_rwObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 15)))

theorem inF4_F4_global_rw : Equiv.Fragment.InF4 F4_global_rwP := by decide +kernel
theorem not_inF3fr_F4_global_rw : ¬ Equiv.Fragment.InF3fr F4_global_rwP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_rw : lower F4_global_rwP = F4_global_rwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_rwP, F4_global_rwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_rw : CorrP F4_global_rwP F4_global_rwM :=
  ⟨lower_F4_global_rw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_rw : FileOk "global_rw.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_rw : startL F4_global_rwM "global_rw.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_rwM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_rw : GlueF3.ArgcFileOk F4_global_rwM "global_rw.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_global_rwM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_rw : ObsV (runV F4_global_rwP) F4_global_rwObs := by
  unfold runV F4_global_rwObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_rwP] []))) = F4_global_rwV from lower_F4_global_rw, F4_global_rwV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_rw.ll`'s Vellvm observation is not `i32 16`. -/
theorem not_obs_F4_global_rw_16 : ¬ ObsV (runV F4_global_rwP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 16)))) := by
  intro h
  have := ObsV.unique obs_F4_global_rw h
  unfold F4_global_rwObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_global_rw : Equiv.Corr.scalarParamsD F4_global_rwP = true := by decide +kernel

/-- **`global_rw.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_global_rw (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_rwP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_rwM "global_rw.ll" o) :
    Agree (RetRel ι) F4_global_rwObs (ObsL (runL F4_global_rwM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_rw scalarParams_F4_global_rw corrP_F4_global_rw fileOk_F4_global_rw argc_F4_global_rw hrun) start_F4_global_rw
    obs_F4_global_rw o ho

/-- `agree_F4_global_rw` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_global_rw_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_rwP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_rwObs (ObsL (runL F4_global_rwM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_rw h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/global_struct.ll` -/

def F4_global_structP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_struct.ll.v.ast"
def F4_global_structV : VProg := vellvm_prog% "data/p3d-programs/F4/global_struct.ll.v.ast"
def F4_global_structM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_struct.ll"
/-- Vellvm's observation of `global_struct.ll` (as `Equiv.Examples.P3dF4.F4_global_structObs`, the recorded run). -/
def F4_global_structObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 108)))

theorem inF4_F4_global_struct : Equiv.Fragment.InF4 F4_global_structP := by decide +kernel
theorem not_inF3fr_F4_global_struct : ¬ Equiv.Fragment.InF3fr F4_global_structP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_struct : lower F4_global_structP = F4_global_structV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_structP, F4_global_structV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_struct : CorrP F4_global_structP F4_global_structM :=
  ⟨lower_F4_global_struct ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_struct : FileOk "global_struct.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_struct : startL F4_global_structM "global_struct.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_structM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_struct : GlueF3.ArgcFileOk F4_global_structM "global_struct.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_global_structM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_struct : ObsV (runV F4_global_structP) F4_global_structObs := by
  unfold runV F4_global_structObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_structP] []))) = F4_global_structV from lower_F4_global_struct, F4_global_structV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_struct.ll`'s Vellvm observation is not `i32 109`. -/
theorem not_obs_F4_global_struct_109 : ¬ ObsV (runV F4_global_structP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 109)))) := by
  intro h
  have := ObsV.unique obs_F4_global_struct h
  unfold F4_global_structObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_global_struct : Equiv.Corr.scalarParamsD F4_global_structP = true := by decide +kernel

/-- **`global_struct.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_global_struct (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_structP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_structM "global_struct.ll" o) :
    Agree (RetRel ι) F4_global_structObs (ObsL (runL F4_global_structM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_struct scalarParams_F4_global_struct corrP_F4_global_struct fileOk_F4_global_struct argc_F4_global_struct hrun) start_F4_global_struct
    obs_F4_global_struct o ho

/-- `agree_F4_global_struct` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_global_struct_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_structP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_structObs (ObsL (runL F4_global_structM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_struct h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/global_vec.ll` -/

def F4_global_vecP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_vec.ll.v.ast"
def F4_global_vecV : VProg := vellvm_prog% "data/p3d-programs/F4/global_vec.ll.v.ast"
def F4_global_vecM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_vec.ll"
/-- Vellvm's observation of `global_vec.ll` (as `Equiv.Examples.P3dF4.F4_global_vecObs`, the recorded run). -/
def F4_global_vecObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))

theorem inF4_F4_global_vec : Equiv.Fragment.InF4 F4_global_vecP := by decide +kernel
theorem not_inF3fr_F4_global_vec : ¬ Equiv.Fragment.InF3fr F4_global_vecP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_global_vec : lower F4_global_vecP = F4_global_vecV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_vecP, F4_global_vecV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_global_vec : CorrP F4_global_vecP F4_global_vecM :=
  ⟨lower_F4_global_vec ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_global_vec : FileOk "global_vec.ll" := by unfold FileOk; decide +kernel

theorem start_F4_global_vec : startL F4_global_vecM "global_vec.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_global_vecM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_global_vec : GlueF3.ArgcFileOk F4_global_vecM "global_vec.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_global_vecM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_global_vec : ObsV (runV F4_global_vecP) F4_global_vecObs := by
  unfold runV F4_global_vecObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_global_vecP] []))) = F4_global_vecV from lower_F4_global_vec, F4_global_vecV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `global_vec.ll`'s Vellvm observation is not `i32 9`. -/
theorem not_obs_F4_global_vec_9 : ¬ ObsV (runV F4_global_vecP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 9)))) := by
  intro h
  have := ObsV.unique obs_F4_global_vec h
  unfold F4_global_vecObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_global_vec : Equiv.Corr.scalarParamsD F4_global_vecP = true := by decide +kernel

/-- **`global_vec.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_global_vec (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_vecP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_global_vecM "global_vec.ll" o) :
    Agree (RetRel ι) F4_global_vecObs (ObsL (runL F4_global_vecM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_global_vec scalarParams_F4_global_vec corrP_F4_global_vec fileOk_F4_global_vec argc_F4_global_vec hrun) start_F4_global_vec
    obs_F4_global_vec o ho

/-- `agree_F4_global_vec` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_global_vec_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_global_vecP) (ι : PtrMap) :
    Agree (RetRel ι) F4_global_vecObs (ObsL (runL F4_global_vecM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_global_vec h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/putchar.ll` -/

def F4_putcharP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/putchar.ll.v.ast"
def F4_putcharV : VProg := vellvm_prog% "data/p3d-programs/F4/putchar.ll.v.ast"
def F4_putcharM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/putchar.ll"
/-- Vellvm's observation of `putchar.ll` (as `Equiv.Examples.P3dF4.F4_putcharObs`, the recorded run). -/
def F4_putcharObs : Obs dvalue := .fin { out := [79, 75, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 3)))

theorem inF4_F4_putchar : Equiv.Fragment.InF4 F4_putcharP := by decide +kernel
theorem not_inF3fr_F4_putchar : ¬ Equiv.Fragment.InF3fr F4_putcharP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_putchar : lower F4_putcharP = F4_putcharV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_putcharP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "putchar")) (callee_attrs F4_putcharP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_putcharP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_putcharP, F4_putcharV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_putchar : CorrP F4_putcharP F4_putcharM :=
  ⟨lower_F4_putchar ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_putchar : FileOk "putchar.ll" := by unfold FileOk; decide +kernel

theorem start_F4_putchar : startL F4_putcharM "putchar.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_putcharM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_putchar : GlueF3.ArgcFileOk F4_putcharM "putchar.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_putcharM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_putchar : ObsV (runV F4_putcharP) F4_putcharObs := by
  unfold runV F4_putcharObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_putcharP] []))) = F4_putcharV from lower_F4_putchar, F4_putcharV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `putchar.ll`'s Vellvm observation is not `i32 4`. -/
theorem not_obs_F4_putchar_4 : ¬ ObsV (runV F4_putcharP) (.fin { out := [79, 75, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 4)))) := by
  intro h
  have := ObsV.unique obs_F4_putchar h
  unfold F4_putcharObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_putchar : Equiv.Corr.scalarParamsD F4_putcharP = true := by decide +kernel

/-- **`putchar.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_putchar (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_putcharP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_putcharM "putchar.ll" o) :
    Agree (RetRel ι) F4_putcharObs (ObsL (runL F4_putcharM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_putchar scalarParams_F4_putchar corrP_F4_putchar fileOk_F4_putchar argc_F4_putchar hrun) start_F4_putchar
    obs_F4_putchar o ho

/-- `agree_F4_putchar` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_putchar_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_putcharP) (ι : PtrMap) :
    Agree (RetRel ι) F4_putcharObs (ObsL (runL F4_putcharM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_putchar h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/puts.ll` -/

def F4_putsP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/puts.ll.v.ast"
def F4_putsV : VProg := vellvm_prog% "data/p3d-programs/F4/puts.ll.v.ast"
def F4_putsM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/puts.ll"
/-- Vellvm's observation of `puts.ll` (as `Equiv.Examples.P3dF4.F4_putsObs`, the recorded run). -/
def F4_putsObs : Obs dvalue := .fin { out := [104, 105, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF4_F4_puts : Equiv.Fragment.InF4 F4_putsP := by decide +kernel
theorem not_inF3fr_F4_puts : ¬ Equiv.Fragment.InF3fr F4_putsP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_puts : lower F4_putsP = F4_putsV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_putsP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs F4_putsP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_putsP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_putsP, F4_putsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_puts : CorrP F4_putsP F4_putsM :=
  ⟨lower_F4_puts ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_puts : FileOk "puts.ll" := by unfold FileOk; decide +kernel

theorem start_F4_puts : startL F4_putsM "puts.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_putsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_puts : GlueF3.ArgcFileOk F4_putsM "puts.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_putsM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_puts : ObsV (runV F4_putsP) F4_putsObs := by
  unfold runV F4_putsObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_putsP] []))) = F4_putsV from lower_F4_puts, F4_putsV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `puts.ll`'s Vellvm observation is not `i32 1`. -/
theorem not_obs_F4_puts_1 : ¬ ObsV (runV F4_putsP) (.fin { out := [104, 105, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  intro h
  have := ObsV.unique obs_F4_puts h
  unfold F4_putsObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- Output mutation: the trace is checked byte for byte; `puts.ll` without its newline is refuted. -/
theorem not_obs_F4_puts_out : ¬ ObsV (runV F4_putsP) (.fin { out := [104, 105] } (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  intro h
  have := ObsV.unique obs_F4_puts h
  unfold F4_putsObs at this
  injection this with ho _
  injection ho with ho
  cases ho

theorem scalarParams_F4_puts : Equiv.Corr.scalarParamsD F4_putsP = true := by decide +kernel

/-- **`puts.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_puts (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_putsP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_putsM "puts.ll" o) :
    Agree (RetRel ι) F4_putsObs (ObsL (runL F4_putsM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_puts scalarParams_F4_puts corrP_F4_puts fileOk_F4_puts argc_F4_puts hrun) start_F4_puts
    obs_F4_puts o ho

/-- `agree_F4_puts` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_puts_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_putsP) (ι : PtrMap) :
    Agree (RetRel ι) F4_putsObs (ObsL (runL F4_putsM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_puts h hrun ι _ (libOk_zero _ _)

/-! ## `data/p3d-programs/F4/puts_local.ll` -/

def F4_puts_localP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/puts_local.ll.v.ast"
def F4_puts_localV : VProg := vellvm_prog% "data/p3d-programs/F4/puts_local.ll.v.ast"
def F4_puts_localM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/puts_local.ll"
/-- Vellvm's observation of `puts_local.ll` (as `Equiv.Examples.P3dF4.F4_puts_localObs`, the recorded run). -/
def F4_puts_localObs : Obs dvalue := .fin { out := [111, 110, 101, 10, 116, 119, 111, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 2)))

theorem inF4_F4_puts_local : Equiv.Fragment.InF4 F4_puts_localP := by decide +kernel
theorem not_inF3fr_F4_puts_local : ¬ Equiv.Fragment.InF3fr F4_puts_localP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_F4_puts_local : lower F4_puts_localP = F4_puts_localV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_puts_localP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs F4_puts_localP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_puts_localP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_puts_localP, F4_puts_localV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_F4_puts_local : CorrP F4_puts_localP F4_puts_localM :=
  ⟨lower_F4_puts_local ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_F4_puts_local : FileOk "puts_local.ll" := by unfold FileOk; decide +kernel

theorem start_F4_puts_local : startL F4_puts_localM "puts_local.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_puts_localM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_F4_puts_local : GlueF3.ArgcFileOk F4_puts_localM "puts_local.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := F4_puts_localM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_F4_puts_local : ObsV (runV F4_puts_localP) F4_puts_localObs := by
  unfold runV F4_puts_localObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F4_puts_localP] []))) = F4_puts_localV from lower_F4_puts_local, F4_puts_localV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `puts_local.ll`'s Vellvm observation is not `i32 3`. -/
theorem not_obs_F4_puts_local_3 : ¬ ObsV (runV F4_puts_localP) (.fin { out := [111, 110, 101, 10, 116, 119, 111, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 3)))) := by
  intro h
  have := ObsV.unique obs_F4_puts_local h
  unfold F4_puts_localObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_F4_puts_local : Equiv.Corr.scalarParamsD F4_puts_localP = true := by decide +kernel

/-- **`puts_local.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_F4_puts_local (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_puts_localP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk F4_puts_localM "puts_local.ll" o) :
    Agree (RetRel ι) F4_puts_localObs (ObsL (runL F4_puts_localM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_F4_puts_local scalarParams_F4_puts_local corrP_F4_puts_local fileOk_F4_puts_local argc_F4_puts_local hrun) start_F4_puts_local
    obs_F4_puts_local o ho

/-- `agree_F4_puts_local` at the zero oracle (`libOk_zero`). -/
theorem agree_F4_puts_local_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 F4_puts_localP) (ι : PtrMap) :
    Agree (RetRel ι) F4_puts_localObs (ObsL (runL F4_puts_localM 0 (pure []) FVM.Orc.zero)) :=
  agree_F4_puts_local h hrun ι _ (libOk_zero _ _)

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll` -/

def s0_fidelity_putscallP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll.v.ast"
def s0_fidelity_putscallV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll.v.ast"
def s0_fidelity_putscallM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll"
/-- Vellvm's observation of `putscall.ll` (as `Equiv.Examples.P3dF4.s0_fidelity_putscallObs`, the recorded run). -/
def s0_fidelity_putscallObs : Obs dvalue := .fin { out := [104, 105, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF4_s0_fidelity_putscall : Equiv.Fragment.InF4 s0_fidelity_putscallP := by decide +kernel
theorem not_inF3fr_s0_fidelity_putscall : ¬ Equiv.Fragment.InF3fr s0_fidelity_putscallP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_putscall : lower s0_fidelity_putscallP = s0_fidelity_putscallV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs s0_fidelity_putscallP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs s0_fidelity_putscallP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs s0_fidelity_putscallP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, s0_fidelity_putscallP, s0_fidelity_putscallV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_s0_fidelity_putscall : CorrP s0_fidelity_putscallP s0_fidelity_putscallM :=
  ⟨lower_s0_fidelity_putscall ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_s0_fidelity_putscall : FileOk "putscall.ll" := by unfold FileOk; decide +kernel

theorem start_s0_fidelity_putscall : startL s0_fidelity_putscallM "putscall.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := s0_fidelity_putscallM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem argc_s0_fidelity_putscall : GlueF3.ArgcFileOk s0_fidelity_putscallM "putscall.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := s0_fidelity_putscallM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_s0_fidelity_putscall : ObsV (runV s0_fidelity_putscallP) s0_fidelity_putscallObs := by
  unfold runV s0_fidelity_putscallObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [s0_fidelity_putscallP] []))) = s0_fidelity_putscallV from lower_s0_fidelity_putscall, s0_fidelity_putscallV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

/-- Value mutation: `putscall.ll`'s Vellvm observation is not `i32 1`. -/
theorem not_obs_s0_fidelity_putscall_1 : ¬ ObsV (runV s0_fidelity_putscallP) (.fin { out := [104, 105, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  intro h
  have := ObsV.unique obs_s0_fidelity_putscall h
  unfold s0_fidelity_putscallObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_s0_fidelity_putscall : Equiv.Corr.scalarParamsD s0_fidelity_putscallP = true := by decide +kernel

/-- **`putscall.ll` once the F4 statement holds**: LLVM2Lean agrees with Vellvm's observation under every
`LibOk` oracle (`E1ok`), given the run hypotheses `RunHypF4`. -/
theorem agree_s0_fidelity_putscall (h : F4Hyp) (hrun : GlueF4.RunHypF4 s0_fidelity_putscallP) (ι : PtrMap) (o : FVM.Orc)
    (ho : LibOk s0_fidelity_putscallM "putscall.ll" o) :
    Agree (RetRel ι) s0_fidelity_putscallObs (ObsL (runL s0_fidelity_putscallM 0 (pure []) o)) :=
  agree_of_E1ok (h ι _ _ _ inF4_s0_fidelity_putscall scalarParams_s0_fidelity_putscall corrP_s0_fidelity_putscall fileOk_s0_fidelity_putscall argc_s0_fidelity_putscall hrun) start_s0_fidelity_putscall
    obs_s0_fidelity_putscall o ho

/-- `agree_s0_fidelity_putscall` at the zero oracle (`libOk_zero`). -/
theorem agree_s0_fidelity_putscall_zero (h : F4Hyp) (hrun : GlueF4.RunHypF4 s0_fidelity_putscallP) (ι : PtrMap) :
    Agree (RetRel ι) s0_fidelity_putscallObs (ObsL (runL s0_fidelity_putscallM 0 (pure []) FVM.Orc.zero)) :=
  agree_s0_fidelity_putscall h hrun ι _ (libOk_zero _ _)

/-! ## Out-of-F4 mutation (the wrapper's premise fails)

The `calloc` mutation is `global_counter.ll` with its counter in a `calloc`'d
block instead of a global. `calloc` is not one of F4's library declarations (`libDeclsOk`), so the
program is not in F4 (nor in F4fr), and `F4Hyp` says nothing about it: no `agree_` follows.

This section mirrors the generated entry `Equiv.Examples.P3dF4.F4_mut_callocP` (and its two
theorems) in `Equiv/Examples/P3dF4.lean`: `Equiv` cannot import the `EquivExamples` library, so the
definition is repeated here. Keep the two in step. -/

def F4_mut_callocP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/mut/calloc.ll.v.ast"
theorem not_inF4_F4_mut_calloc : ¬ Equiv.Fragment.InF4 F4_mut_callocP := by decide +kernel
theorem not_inF4fr_F4_mut_calloc : ¬ Equiv.Fragment.InF4fr F4_mut_callocP := by decide +kernel

end Equiv.Whole.ExamplesRunF4
