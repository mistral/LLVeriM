import Equiv.Whole.F5
import Equiv.Whole.ExamplesRunF5F6
import Equiv.Whole.E3Examples
import Equiv.Examples.P3dF5

/-!
# The mutations of `equiv_F5_stmt` (rule 6)

The instances are the eleven F5 corpus pairs (`ExamplesRunF5F6.agree_F5_*`, every premise proved).
The mutations move a program across one premise or across the notion:

* **`InF5`**: `F5/mut fadd_fp80.ll` (an `x86_fp80` `fadd`) is not F5
  (`Examples.P3dF5.not_inF5_F5_mut_fadd_fp80`), and nor is `D-0033.ll` (`uitofp i33` to `float`,
  `i65` to `double`: the operand widths `opF5` refuses, `not_inF5_D0033`). So D-0033 is excluded by
  the decider, as `GlueF5.itofpFits_of_width` uses, not by a run hypothesis.
* **The notion (E3, not E2)**: `D-0011.ll` (`fadd double sNaN, 3.14`, then its bits compared with
  the sNaN's) meets every premise of `equiv_F5_stmt` (`premises_D0011`) and E2 fails on it
  (`not_E2_D0011`): at `Orc.zero` LLVM2Lean picks the preferred NaN and returns `i32 0`, Vellvm keeps
  the payload and returns `i32 1`. So a statement at E2 would be false; `equiv_F5_stmt`'s E3 is the
  notion D-0011 allows.
-/

namespace Equiv.Whole.F5Mutations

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

/-! ## `InF5`: `fadd x86_fp80` and D-0033 -/

/-- `F5/mut fadd_fp80.ll` is not F5 (restated from `Examples.P3dF5`). -/
theorem not_inF5_fadd_fp80 : ¬ Equiv.Fragment.InF5 Equiv.Examples.P3dF5.F5_mut_fadd_fp80P :=
  Equiv.Examples.P3dF5.not_inF5_F5_mut_fadd_fp80

/-- `D-0033.ll`, Vellvm's parse. -/
def d33P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0033.v.ast"

/-- **`D-0033.ll` is not F5**: its `uitofp i33 … to float` and `[su]itofp i65 … to double` are
wider than `opF5` admits. -/
theorem not_inF5_D0033 : ¬ Equiv.Fragment.InF5 d33P := by decide +kernel

/-! ## The notion: D-0011 -/

def d11P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0011.v.ast"
def d11V : VProg := vellvm_prog% "differences/D-0011.v.ast"
def d11M : LLVM2Lean.IR.Module := ll_file% "differences/D-0011.ll"
/-- Vellvm's observation of `D-0011.ll`: `i32 1` (`Sim/Examples/D0011.obs_D0011`, on the same text). -/
def d11Obs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

theorem inF5_d11 : Equiv.Fragment.InF5 d11P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_d11 : lower d11P = d11V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d11P, d11V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_d11 : CorrP d11P d11M :=
  ⟨lower_d11 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_d11 : FileOk "D-0011.ll" := by unfold FileOk; decide +kernel

theorem start_d11 : startL d11M "D-0011.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d11M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem scalarParams_d11 : Equiv.Corr.scalarParamsD5 d11P = true := by decide +kernel

theorem argc_d11 : GlueF3.ArgcFileOk d11M "D-0011.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := d11M.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

theorem runHyp_d11 : GlueF4.RunHypF4 d11P :=
  GlueF5.runHypF4_callFree (by rw [lower_d11]; decide +kernel) (by rw [lower_d11]; decide +kernel)

/-- **`D-0011.ll` meets every premise of `equiv_F5_stmt`.** -/
theorem premises_D0011 :
    Equiv.Fragment.InF5 d11P ∧ Equiv.Corr.scalarParamsD5 d11P = true ∧ CorrP d11P d11M ∧
      FileOk "D-0011.ll" ∧ GlueF3.ArgcFileOk d11M "D-0011.ll" ∧ GlueF4.RunHypF4 d11P :=
  ⟨inF5_d11, scalarParams_d11, corrP_d11, fileOk_d11, argc_d11, runHyp_d11⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's run of `D-0011.ll`: `fadd` keeps the sNaN's payload, the bits compare equal, `i32 1`. -/
theorem obs_d11 : ObsV (runV d11P) d11Obs := by
  unfold runV d11Obs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d11P] []))) = d11V from lower_d11, d11V, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

section L
open LLVM2Lean FVM LLVM2Lean.IR

/-- LLVM2Lean's run of `D-0011.ll` at `Orc.zero`, evaluated in the kernel: the preferred NaN, `ret 0`. -/
theorem d11_run0 : E3Examples.quietRet (Exec.run {} d11M (Exec.callSetup d11M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

theorem runL_d11_0 : ObsL (runL d11M 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 0))) :=
  E3Examples.ObsL_of_quietRet d11_run0

end L

/-- **E2 fails on `D-0011.ll`**, a program meeting every premise of `equiv_F5_stmt`: at `Orc.zero`
LLVM2Lean returns 0, Vellvm 1. So `equiv_F5` cannot be stated at E2 (or E1). -/
theorem not_E2_D0011 (ι : PtrMap) : ¬ E2 ι d11P d11M "D-0011.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d11] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_d11, runL_d11_0] at hA
  obtain ⟨-, h⟩ := hA
  have h' : RetRel ι (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1))) (.int 32 (.val 0)) := h
  generalize hw : (LLVM2Lean.IR.Val.int 32 (.val 0)) = w at h'
  cases h' with
  | int => exact absurd hw (by decide)

end Equiv.Whole.F5Mutations
