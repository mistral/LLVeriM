import Equiv.Whole.E3Examples

/-!
# The Vellvm side of D-0051

`differences/D-0051.ll`: `%p = alloca i32, align 4`, `store i32 7`, then
`%q = getelementptr i32, ptr %p` with no index, `load i32, ptr %q`, and `ret` the loaded value.
Vellvm's `gep_steps` raises on an empty index list (`Vellvm/Semantics/Operations/Gep.lean:133`), so
the run ends in a `FailureE` event: no claim (`noClaim .vFailure`). That matches the
`.vellvm-i.json` beside the program ("gep_steps: no indices", exit 2).

The control `gep_oneidx.ll` is the same program
with `, i64 0` added: `@main` returns `i32 7`. That is the mutation's other side.

Both programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`).
-/

namespace Equiv.Differences.Vellvm.D0051
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false
@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-- A failure event ends the run with `noClaim .vFailure` (`V.node`, Obs.lean), in the style of
`ObsV_Vis_UB` (VLaws.lean). -/
theorem ObsV_Vis_Failure (u : Unit) (k : Empty → V.Tree) (o : Out) (e : End dvalue) :
    ObsV (Vis (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (FailureE.Throw u)))))) k : V.Tree) (.fin o e) ↔
      o = {} ∧ e = .noClaim .vFailure := by
  rw [ObsV_of_node_inr
    (t := (Vis (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (FailureE.Throw u)))))) k : V.Tree))
    (e := .noClaim .vFailure) (by simp [V.node, observe_Vis])]
  simp

/-- D-0051.ll, Vellvm's parse. -/
def d51P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0051.v.ast"
def d51V : VProg := vellvm_prog% "differences/D-0051.v.ast"
/-- The control `gep_oneidx.ll`, Vellvm's parse. -/
def d51cP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/gep-no-indices/gep_oneidx.v.ast"
def d51cV : VProg := vellvm_prog% "fixtures/gep-no-indices/gep_oneidx.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d51 : lower d51P = d51V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d51P, d51V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 10000 in
theorem lower_d51c : lower d51cP = d51cV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d51cP, d51cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0051, Vellvm side**: the `getelementptr` with no index fails (`gep_steps: no indices`), so
Vellvm makes no claim. -/
theorem obs_D0051 : ObsV (runV d51P) (.fin {} (.noClaim .vFailure)) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d51P] []))) = d51V from lower_d51, d51V, Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ObsV_Vis_Failure, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **The control** (`getelementptr i32, ptr %p, i64 0`): `@main` returns `i32 7`. -/
theorem obs_D0051_ctl : ObsV (runV d51cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d51cP] []))) = d51cV from lower_d51c, d51cV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0051
