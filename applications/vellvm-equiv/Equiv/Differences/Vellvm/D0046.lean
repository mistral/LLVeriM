import Equiv.Whole.ExamplesRunCommon
import Equiv.Differences.Vellvm.D0051

/-!
# The Vellvm side of D-0046

`differences/D-0046.ll`: `define i32 @malloc(i32 %x) { ret i32 0 }` (never called) and
`define i32 @main() { ret i32 0 }`. Vellvm's `allocate_declaration` gives no address to a name that
`is_intrinsic` accepts (`malloc`, `free` and the `llvm.` families), and `address_one_function` then
reads the definition's address with `gread`, which fails on the missing name: "Could not look up
global id malloc", a `FailureE`, before `@main` runs. So the run makes no claim
(`noClaim .vFailure`), as the `.vellvm-i.json` beside the program records (exit 2).

The control `define_other_ctl.ll` is the same module with
the definition named `@mymalloc`: `@main` returns `i32 0`. That is the mutation's other side.

Both programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`).
-/

namespace Equiv.Differences.Vellvm.D0046
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Differences.Vellvm.D0051 (ObsV_Vis_Failure)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.pos_eq_dec_self
set_option linter.unusedSimpArgs false

/-- D-0046.ll, Vellvm's parse. -/
def d46P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0046.v.ast"
def d46V : VProg := vellvm_prog% "differences/D-0046.v.ast"
/-- The control `define_other_ctl.ll`, Vellvm's parse. -/
def d46cP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0046/define_other_ctl.v.ast"
def d46cV : VProg := vellvm_prog% "fixtures/d0046/define_other_ctl.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d46 : lower d46P = d46V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d46P, d46V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 10000 in
theorem lower_d46c : lower d46cP = d46cV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d46cP, d46cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0046, Vellvm side**: `@malloc` has no address ("Could not look up global id malloc"), so
Vellvm makes no claim. -/
theorem obs_D0046 : ObsV (runV d46P) (.fin {} (.noClaim .vFailure)) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d46P] []))) = d46V from lower_d46, d46V,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ObsV_Vis_Failure, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **The control** (`@mymalloc`): `@main` returns `i32 0`. -/
theorem obs_D0046_ctl : ObsV (runV d46cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d46cP] []))) = d46cV from lower_d46c, d46cV,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0046
