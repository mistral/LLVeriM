import Equiv.Whole.ExamplesRunF5F6
import Equiv.Whole.CallPremState
import Equiv.Sim.VDenoteLibNe

/-!
# A whole-program instance of `equiv_F5_stmt` with a float-parameter call

The eleven F5 corpus pairs of
`ExamplesRunF5F6` are call-free, so their `RunHypF4` comes from `GlueF5.runHypF4_callFree`. Here is
an instance whose run has a call with a `double` argument:
`data/f5-corr/double_param_call.ll`, `define i32 @f(double %x)` (`fmul` by `2.0`, then
`fptosi`) called from `@main` as `call i32 @f(double 1.5)`. Vellvm's `-i` result is `i32 3`.

Every premise of `equiv_F5_stmt` is proved on this pair: `InF5`, `scalarParamsD5 = true` (and
`scalarParamsD = false`: F3/F4's parameter condition rejects it), `CorrP`, `FileOk`, `ArgcFileOk`,
and `GlueF4.RunHypF4`. Also proved: Vellvm's observation (`obs_`, by `vstep`) and one value mutation
(`not_obs_`, through `ObsV.unique`). `agree_F5_dblParam` is the conclusion under
`h : equiv_F5_stmt`, in the `ExamplesRunF5F6` pattern.

**`RunHypF4` with a call.** `FnF4RunHypNoMem.runHypF4_quiet` gives five of the six clauses on a
program with no memory instruction and no intrinsic call (`quietD`, decided). Calls of defined
functions are allowed there. The sixth, `PutsDefined`, is not syntactic: `BadPutsByte` reads the
callee's binding in the function table `F`. `putsDefined_of_defCalls` discharges it on every
program whose calls all name a definition of `lower p` by a global identifier (`defCallsD`,
decided):
* the head is an instruction of a definition's block (`CallPremState.Reach4.head_mem`), so the
  callee is `@g` for a definition `dg`;
* `Reach4`'s entry pin (`PinF4`, its `FunTable` conjunct) binds `@g` in the entry's global
  environment to some `gv` with `lookup_defn gv F = some (denote_function dg)`, and the global
  environment does not change along the run (`VSteps4.genv_eq`);
* so the callee evaluates to `gv` (`EvalTo.det`), and `BadPutsByte`'s `puts_denotation` would be
  `denote_function dg`, which `VDenoteLibNe.denote_function_ne_puts` refutes.

So `RunHypF4` holds on every call program that is `quietD` and `defCallsD`: there is no vacuity
in `equiv_F5_stmt`'s run hypothesis on call programs. Standard axioms only.
-/

set_option autoImplicit false

namespace Equiv.Whole.ExamplesRunF5Call

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-! ## `PutsDefined` on programs whose calls name definitions -/

section DefCalls

open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT EvalTo isCall)
open Equiv.Whole.GlueF4 (Reach4 PutsDefined BadPutsByte)

/-- `i`, if it is a call, calls a definition of `q` by its global name. -/
def defCallI (q : mcfg dtyp) (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Call (_, EXP_Ident (ID_Global g)) _ _ _ =>
      q.m_definitions.any fun dg => decide (dc_name (df_prototype dg) = g)
  | INSTR_Call _ _ _ _ => false
  | _ => true

/-- **The decider**: every call of every block of every definition of `q` names a definition of
`q` by a global identifier. -/
def defCallsD (q : mcfg dtyp) : Bool :=
  q.m_definitions.all fun df => (blks (df_instrs df)).all fun b => b.blk_code.all (defCallI q)

/-- **`PutsDefined` of a program whose calls all name definitions**: the callee evaluates to a
definition's binding, whose denotation is not `puts`'. -/
theorem putsDefined_of_defCalls {p : Equiv.Fragment.Prog}
    (hd : defCallsD (Equiv.Corr.lower p) = true) : PutsDefined p := by
  intro F x hx
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, k, d, hc, hf, hlk, -⟩
  obtain ⟨df, hdf, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx hc
  have hci : defCallI (Equiv.Corr.lower p) ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) = true :=
    List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hd df hdf) b hb) _ hi
  obtain ⟨fv0, a, s0, x0, -, he, hs, -, -, -, hP⟩ := hx
  have hg : x.st.2.2 = s0.2.2 := hs.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)
  match f, hci with
  | EXP_Ident (ID_Global g), hci =>
    simp only [defCallI, List.any_eq_true, decide_eq_true_eq] at hci
    obtain ⟨dg, hdg, rfl⟩ := hci
    obtain ⟨gv, hfind, hdef⟩ := hP.2.1.2 dg hdg
    have hgv : Maps.lookup (dc_name (df_prototype dg)) (Equiv.Sim.VInstr.globals x.st) = some gv := by
      show RM.find (dc_name (df_prototype dg)) x.st.2.2 = some gv
      rw [hg]; exact hfind
    have hev : EvalTo F none (EXP_Ident (ID_Global (dc_name (df_prototype dg)))) x.st gv :=
      Equiv.Whole.PutsStrF4.evalTo_global hgv
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hf
    subst this
    rw [hdef] at hlk
    exact Equiv.Sim.VDenoteLibNe.denote_function_ne_puts dg (Option.some.inj hlk)

/-- **`RunHypF4` of a quiet program whose calls all name definitions** (calls allowed). -/
theorem runHypF4_defCalls {p : Equiv.Fragment.Prog}
    (hq : FnF4RunHypNoMem.quietD (Equiv.Corr.lower p) = true)
    (hd : defCallsD (Equiv.Corr.lower p) = true) : GlueF4.RunHypF4 p :=
  FnF4RunHypNoMem.runHypF4_quiet hq (putsDefined_of_defCalls hd)

end DefCalls

/-! ## `data/f5-corr/double_param_call.ll` (F5, a call with a `double` argument) -/

def dblParamP : Equiv.Fragment.Prog := vellvm_ast% "data/f5-corr/double_param_call.ll.v.ast"
def dblParamV : VProg := vellvm_prog% "data/f5-corr/double_param_call.ll.v.ast"
def dblParamM : LLVM2Lean.IR.Module := ll_file% "data/f5-corr/double_param_call.ll"
/-- Vellvm's observation of `double_param_call.ll` (`vellvm -i`: `i32 3`). -/
def dblParamObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))

theorem inF5_dblParam : Equiv.Fragment.InF5 dblParamP := by decide +kernel
theorem not_inF4fr_dblParam : ¬ Equiv.Fragment.InF4fr dblParamP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_dblParam : lower dblParamP = dblParamV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs dblParamP) =
    some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs dblParamP) =
    some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs dblParamP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, dblParamP, dblParamV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_dblParam : CorrP dblParamP dblParamM :=
  ⟨lower_dblParam ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_dblParam : FileOk "double_param_call.ll" := by unfold FileOk; decide +kernel

theorem start_dblParam : startL dblParamM "double_param_call.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := dblParamM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_dblParam : ObsV (runV dblParamP) dblParamObs := by
  unfold runV dblParamObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dblParamP] []))) = dblParamV from lower_dblParam, dblParamV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

/-- Value mutation: `double_param_call.ll`'s Vellvm observation is not `i32 4`. -/
theorem not_obs_dblParam_4 : ¬ ObsV (runV dblParamP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4)))) := by
  intro h
  have := ObsV.unique obs_dblParam h
  unfold dblParamObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

theorem scalarParams_dblParam : Equiv.Corr.scalarParamsD5 dblParamP = true := by decide +kernel
/-- F3/F4's parameter condition rejects the `double` parameter: the pair is new at F5. -/
theorem not_scalarParamsF3_dblParam : Equiv.Corr.scalarParamsD dblParamP = false := by decide +kernel

theorem argc_dblParam : GlueF3.ArgcFileOk dblParamM "double_param_call.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 1) (fn := dblParamM.funcs[1]) _ (by decide +kernel) (by rfl) (by rfl)

/-- The run has a call: `GlueF5.runHypF4_callFree` does not apply. -/
theorem not_callFree_dblParam : GlueF5.callFreeD (lower dblParamP) = false := by
  rw [lower_dblParam]; decide +kernel

/-- **`double_param_call.ll`'s run hypotheses**, over every `Reach4` position, with the call
`@f(double 1.5)` (`runHypF4_defCalls`). -/
theorem runHyp_dblParam : GlueF4.RunHypF4 dblParamP :=
  runHypF4_defCalls (by rw [lower_dblParam]; decide +kernel) (by rw [lower_dblParam]; decide +kernel)

/-- **`double_param_call.ll` once the F5 statement holds** (E3): some oracle makes LLVM2Lean's run
agree with Vellvm's observation `i32 3`. Every premise of `equiv_F5_stmt` is proved above. -/
theorem agree_F5_dblParam (h : equiv_F5_stmt) (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) dblParamObs (ObsL (runL dblParamM 1 (pure []) o)) :=
  agree_of_E3 (h ι _ _ _ inF5_dblParam scalarParams_dblParam corrP_dblParam fileOk_dblParam
    argc_dblParam runHyp_dblParam) start_dblParam obs_dblParam

end Equiv.Whole.ExamplesRunF5Call
