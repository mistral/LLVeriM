import Equiv.Sim.VExamples
import Equiv.Corr.Literal
import Equiv.Corr.Fragment

/-!
# The Vellvm side of D-0055

`differences/D-0055.ll`: `@main` stores 1 to an `alloca` `%a`, reads its address with
`ptrtoaddr`, casts it back with `inttoptr`, stores 2 through the cast and returns the load of `%a`.
In Vellvm `inttoptr` gives wildcard provenance (`int_to_ptr … wildcard_prov`,
Vellvm/Semantics/Implementations/Memory.lean:169), which "can access anything" (`access_allowed`,
Provenance.lean:60-67), and `ptrtoaddr` shares `ptrtoint`'s branch, so the store writes `%a` and the
program returns 2, as the `.vellvm-i.json` beside it records. The control `D-0055-ctl.ll`
(`ptrtoint` in place of `ptrtoaddr`) returns 2 as well (`obs_D0055_ctl`).

The programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`). The run
is the Lean interpreter's (`interpreter ["todo"] (link_all [p] [])`, as
`Equiv.Whole.runV`), written out so
that this file does not import `Equiv.Whole`.
-/

namespace Equiv.Differences.Vellvm.D0055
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

/-- The Lean interpreter's run of `p` (`Equiv.Whole.runV`'s body). -/
abbrev runV (p : Equiv.Fragment.Prog) : V.Tree :=
  interpreter [string% "todo"] (link_all [p] [])

/-- D-0055.ll, Vellvm's parse. -/
def d55P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0055.v.ast"
def d55V : VProg := vellvm_prog% "differences/D-0055.v.ast"
/-- The control `D-0055-ctl.ll`, Vellvm's parse. -/
def d55cP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0055-ctl.v.ast"
def d55cV : VProg := vellvm_prog% "differences/D-0055-ctl.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d55 : lower d55P = d55V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d55P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d55P = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, d55P, d55V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0055, Vellvm side**: the store through `inttoptr (ptrtoaddr %a)` (wildcard provenance) writes
`%a`, and `@main` returns `i32 2`. -/
theorem obs_D0055 : ObsV (runV d55P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d55P] []))) = d55V from lower_d55, d55V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 10000 in
theorem lower_d55c : lower d55cP = d55cV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d55cP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d55cP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, d55cP, d55cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **The control** (`D-0055-ctl.ll`, `ptrtoint` in place of `ptrtoaddr`): `@main` returns `i32 2` as well. -/
theorem obs_D0055_ctl : ObsV (runV d55cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d55cP] []))) = d55cV from lower_d55c, d55cV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0055
