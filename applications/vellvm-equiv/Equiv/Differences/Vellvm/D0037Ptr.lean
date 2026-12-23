import Equiv.Sim.VExamples
import Equiv.Corr.Literal
import Equiv.Corr.Fragment
import Equiv.Sim.VDenote

/-!
# The Vellvm side of D-0037-ptr

`differences/D-0037-ptr.ll`: `%p = freeze ptr poison`, `%a = ptrtoint ptr %p to i64`,
`%r = trunc i64 %a to i32`, `ret i32 %r`. Vellvm's `freeze` of poison draws a value
(`Freeze.lean`, `freeze_base`), and its executable `DrawE` handler answers the type's default
value (`Handlers/Draw.lean`, `handle_draw`; `default_dvalue_of_dtyp`), for `ptr` the null address.
So `main` returns `i32 0`, as the recorded `vellvm -i` run does (`D-0037-ptr.vellvm-i.json`,
"Program terminated with: i32 0").

The program is Vellvm's own parse (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proof is symbolic execution by `vstep`
(`Equiv/Sim/VTactic.lean`), with the freeze and draw definitions added to its set, as `obs_D0037`
(Vellvm/D0037.lean). The run is Vellvm in Lean's (`interpreter ["todo"] (link_all [p] [])`, as
`Equiv.Whole.runV`), written out so that this file does not import `Equiv.Whole`.
-/

namespace Equiv.Differences.Vellvm.D0037Ptr
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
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

/-- D-0037-ptr.ll, Vellvm's parse. -/
def d37pP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0037-ptr.v.ast"
def d37pV : VProg := vellvm_prog% "differences/D-0037-ptr.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d37p : lower d37pP = d37pV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d37pP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d37pP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, d37pP, d37pV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0037-ptr, Vellvm side**: `freeze ptr poison` is the null address in Vellvm's executable
semantics, so `ptrtoint`/`trunc` give 0 and `main` returns `i32 0`. -/
theorem obs_D0037Ptr : ObsV (runV d37pP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d37pP] []))) = d37pV
    from lower_d37p, d37pV, Vellvm.Semantics.Operations.Freeze.freeze,
    Vellvm.Semantics.Operations.Freeze.freeze.freeze_h, Vellvm.Semantics.Operations.Freeze.freeze_base,
    poison_of_dtyp, Vellvm.Semantics.LLVMEvents.draw, fused_draw,
    Vellvm.Semantics.Handlers.Draw.handle_draw, default_dvalue_of_dtyp,
    default_dvalue_base_of_dtyp_base, default_dvalue_of_dtyp_i, translate_vis, translate_ret,
    translate_tau, translate_bind]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0037Ptr
