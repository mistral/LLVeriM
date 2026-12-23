import Equiv.Whole.ExamplesRunCommon
import Equiv.Sim.VDenote

/-!
# The Vellvm side of D-0037-b

`differences/D-0037-b.ll`, D-0037's second witness (a fuzzer program): `%v11 = trunc nuw i33
3721946493 to i16` is poison, `%v14 = freeze i16 %v11` draws, and `%v19` (its `zext`) is printed by 8
`putchar` calls, then `%v21` by 4 and `%v49` by 8, each line ended by `putchar(10)`; `@main` returns
`sext i16 %v1` = 13242. Vellvm's `freeze` of poison draws the type's default value, 0
(`Freeze.lean`, `freeze_base`; `Handlers/Draw.lean`, `handle_draw`), so every printed nibble is
`'A'` and the run prints `AAAAAAAA`, `AAAA`, `AAAAAAAA` and returns `i32 13242`, as the recorded
`vellvm -i` run does (`D-0037-b.vellvm-i.json`). The theorem pins the output as well as the return
value.

The program is Vellvm's own parse (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`),
with the freeze and draw definitions (as `obs_D0037`) and `putchar`'s library denotation (as
`obs_D0049_ctl`) added to its set.
-/

namespace Equiv.Differences.Vellvm.D0037B
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret pos_eq_dec_self)
open Vellvm.Semantics.Handlers.Intrinsics
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.pos_eq_dec_self
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- D-0037-b.ll, Vellvm's parse. -/
def d37bP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0037-b.v.ast"
set_option maxHeartbeats 4000000 in
def d37bV : VProg := vellvm_prog% "differences/D-0037-b.v.ast"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_d37b : lower d37bP = d37bV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d37bP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "putchar")) (callee_attrs d37bP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d37bP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d37bP, d37bV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- **D-0037-b, Vellvm side**: the frozen `i16` is 0, so the run prints `AAAAAAAA`, `AAAA`,
`AAAAAAAA` (one line each) and `@main` returns `i32 13242`. -/
theorem obs_D0037_b : ObsV (runV d37bP)
    (.fin { out := [65,65,65,65,65,65,65,65,10,65,65,65,65,10,65,65,65,65,65,65,65,65,10] }
      (.ret (DVALUE_I 32 (Integers.repr 32 13242)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d37bP] []))) = d37bV
    from lower_d37b, d37bV, vagg,
    Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
    Vellvm.Semantics.Operations.Freeze.freeze_base, poison_of_dtyp, Vellvm.Semantics.LLVMEvents.draw,
    fused_draw, Vellvm.Semantics.Handlers.Draw.handle_draw, default_dvalue_of_dtyp,
    default_dvalue_base_of_dtyp_base, default_dvalue_of_dtyp_i, translate_vis, translate_ret,
    translate_tau, translate_bind,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.LLVMEvents.io_stdout,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB,
    ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

end Equiv.Differences.Vellvm.D0037B
