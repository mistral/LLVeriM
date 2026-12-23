import Equiv.Sim.VExamples
import Equiv.Corr.Literal
import Equiv.Corr.Fragment

/-!
# The Vellvm side of D-0056

`differences/D-0056.ll`: `@g = external global i32` (a declaration, no initialiser) and
`@main` returns the `load i32` of `@g`. Vellvm allocates a declared global and stores poison in it
(`allocate_global`, `initialize_global`: a global with `g_exp = none` is stored
`poison_of_dtyp`, Vellvm/Semantics/TopLevel.lean:173-179, :234-253), so the
load reads poison and `@main` returns poison, as the `.vellvm-i.json` beside it records
("Program terminated with: poison"). The control `D-0056-ctl.ll` (`@g = global i32 0`, a
definition) returns `i32 0` (`obs_D0056_ctl`).

The programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`). The run
is Vellvm in Lean's (`interpreter ["todo"] (link_all [p] [])`, as `Equiv.Whole.runV`), written out so
that this file does not import `Equiv.Whole`.
-/

namespace Equiv.Differences.Vellvm.D0056
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option linter.unusedSimpArgs false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Struct_nil (env) : typ_to_dtyp env (TYPE_Struct []) = DTYPE_Struct false [] := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

/-- Vellvm in Lean's run of `p` (`Equiv.Whole.runV`'s body). -/
abbrev runV (p : Equiv.Fragment.Prog) : V.Tree :=
  interpreter [string% "todo"] (link_all [p] [])

/-- D-0056.ll, Vellvm's parse. -/
def d56P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0056.v.ast"
def d56V : VProg := vellvm_prog% "differences/D-0056.v.ast"
/-- The control `D-0056-ctl.ll`, Vellvm's parse. -/
def d56cP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0056-ctl.v.ast"
def d56cV : VProg := vellvm_prog% "differences/D-0056-ctl.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d56 : lower d56P = d56V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d56P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d56P = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, d56P, d56V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

/-- Vellvm's contents of the declaration `@g : i32` (`initialize_global`, `g_exp = none`). -/
theorem poison_i32 (sz) : poison_of_dtyp (DTYPE_Base (DTYPE_I sz)) = DVALUE_Base DVALUE_Poison := by
  simp [poison_of_dtyp, dtyp_is_empty]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **D-0056, Vellvm side**: the load from the declaration `@g` reads poison, and `@main` returns
poison. -/
theorem obs_D0056 : ObsV (runV d56P) (.fin {} (.ret (DVALUE_Base DVALUE_Poison))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d56P] []))) = d56V from lower_d56, d56V,
    poison_i32]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 10000 in
theorem lower_d56c : lower d56cP = d56cV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d56cP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d56cP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, d56cP, d56cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **The control** (`D-0056-ctl.ll`, `@g = global i32 0`, a definition): `@main` returns `i32 0`. -/
theorem obs_D0056_ctl : ObsV (runV d56cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d56cP] []))) = d56cV from lower_d56c, d56cV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0056
