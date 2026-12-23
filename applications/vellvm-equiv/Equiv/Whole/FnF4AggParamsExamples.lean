import Equiv.Whole.FnF4AggParams
import Equiv.Whole.FnF4Agg
import Equiv.Whole.FnF4Examples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6: an aggregate parameter (F4ca-389)

The program is `data/fn-call/fn_call_aggp.ll`, a program of the development's
random generator (fragment F4ca, seed 389), verbatim apart from the first comment line (recorded
with Vellvm's `vellvm -i`). Its callee `@h1([4 x i16] %a0) -> [4 x i16]` (index 1)
takes the else branch (`icmp samesign ne i1 true, true` is false), calls `@h0(<2 x i32>)` three
times (an `alloca`/`store`/`load` callee with a **vector parameter**), then `alloca`s, stores and
loads a `<4 x i8>` and returns `insertvalue (insertvalue (insertvalue %a0, -32768, 3), 8, 3), 16, 2`.
`@main` calls it as `@h1([4 x i16] [i16 2, i16 -32767, i16 3, i16 32051])`.

* **The program is outside tier (i)**: `@h0` has a `<2 x i32>` parameter and `@h1` a `[4 x i16]`
  parameter, so `scalarParamsD` fails (`not_scalarParams_aggp`) and neither callee is a
  `ScalarParamsCall`; `equiv_F4_call_agg` does not apply.
* **Premises of the new statement**: `inF4_aggp`, `aggParams_aggp`, `fnIdx_aggp_h1`, `corrP_aggp`
  (via `lower_aggp`), `entryMap_aggp`, `argsCall_aggp_h1` (with `TyRel [4 x i16]` for the return and
  `ArgsRel` for the argument at every map), so `argsRelEntry_aggp_h1`.
* **Both sides, evaluated (not read from the source)**: LLVM2Lean's call returns
  `.agg [i16 2, i16 -32767, i16 16, i16 8]` at `Orc.zero` (`run_h1_zero`, kernel); Vellvm's returns
  `[i16 2, i16 -32767, i16 16, i16 8]` (`obs_h1`, by `vstep` through the three calls of `@h0`). The two
  are related at `[4 x i16]` (`valRel_h1`), so the call results agree (`agree_h1_zero`).
* **Mutation (rule 6, every premise kept)**: the object mutated is the **observation in the
  conclusion**, lane 3 of the returned array (`8` → `9`). The program, the callee, the arguments and
  the runs are the real ones, so every premise discharged in `e1ok_h1_of_runHyp` still holds. The
  mutated conclusion is false on both sides: Vellvm does not observe `[2, -32767, 16, 9]`
  (`not_obsV_h1_lane3`, from `obs_h1`), and LLVM2Lean's real run agrees with it under no entry map
  (`not_agree_h1_lane3`, from `run_h1_zero`), so the conclusion at this call with that observation
  fails (`not_conclusion_h1_lane3`). The conclusion therefore pins every lane of the result.
* **Premise sensitivity (one argument lane)**: with lane 0 of LLVM2Lean's argument changed from `2` to
  `5` (Vellvm's unchanged), LLVM2Lean returns `.agg [i16 5, i16 -32767, i16 16, i16 8]`
  (`run_h1_m5_zero`, kernel), related to Vellvm's result under no map (`not_callRet_h1_m5`), so
  `E1okCall` fails (`not_e1ok_h1_m5`). This does **not** falsify the statement: the premise
  `ArgsRelEntry` rejects that pair (`not_argsRel_V_L5`), as it must. Changing the lane on both sides
  keeps the arguments related (`argsRel_m5`) and moves both results together.
* **Through the headline** (`e1ok_h1_of_runHyp`): every premise of `equiv_F4_call_aggp_stmt` but the
  run hypotheses holds for this call, so the statement gives `E1okCall` from `RunHypF4Call`. The
  statement is a hypothesis until its proof; the run hypotheses are not
  discharged here.
-/

namespace Equiv.Whole.FnF4AggParamsExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Bridge (PtrMap ValRel MemMap)
open Equiv.Whole.RelEntry (ArgsRel)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `fn_call_aggp.ll` (Vellvm). -/
def aggpP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_aggp.ll.v.ast"
/-- `fn_call_aggp.ll` (LLVM2Lean). -/
def aggpM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_aggp.ll"

/-- `[4 x i16]`. -/
abbrev a4i16 : dtyp := DTYPE_Array false 4 (DTYPE_Base (DTYPE_I 16))
/-- Vellvm's `i16 k`. -/
abbrev vI16 (k : Z) : dvalue := DVALUE_Base (DVALUE_I 16 (Integers.repr 16 k))
/-- Vellvm's `[4 x i16] [a, b, c, d]`. -/
abbrev vA (a b c d : Z) : dvalue := DVALUE_Array false [vI16 a, vI16 b, vI16 c, vI16 d]
/-- LLVM2Lean's `i16 k`. -/
abbrev lI16 (k : Int) : LLVM2Lean.IR.Val := .int 16 (.val (BitVec.ofInt 16 k))
/-- LLVM2Lean's `[4 x i16] [a, b, c, d]`. -/
abbrev lA (a b c d : Int) : LLVM2Lean.IR.Val := .agg [lI16 a, lI16 b, lI16 c, lI16 d]
/-- The Vellvm arguments `([4 x i16] [2, -32767, 3, 32051])`, as `@main` passes them. -/
abbrev argsV : List (dtyp × dvalue) := [(a4i16, vA 2 (-32767) 3 32051)]
/-- The LLVM2Lean arguments `([4 x i16] [2, -32767, 3, 32051])`. -/
abbrev argsL : List LLVM2Lean.IR.Val := [lA 2 (-32767) 3 32051]
/-- The mutated Vellvm arguments: lane 0 is `5`. -/
abbrev argsV5 : List (dtyp × dvalue) := [(a4i16, vA 5 (-32767) 3 32051)]
/-- The mutated LLVM2Lean arguments: lane 0 is `5`. -/
abbrev argsL5 : List LLVM2Lean.IR.Val := [lA 5 (-32767) 3 32051]

/-! ## `fn_call_aggp.ll`, lowered -/

section lowerAggp
set_option linter.unusedSimpArgs false
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4Examples (fnCall_tI fnCall_tP fnCall_tF)
set_option maxHeartbeats 4000000 in
/-- `fn_call_aggp.ll`, lowered (Vellvm). -/
noncomputable def aggpV : VProg := vellvm_prog% "data/fn-call/fn_call_aggp.ll.v.ast"
theorem aggp_tVoid (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lower_aggp : lower aggpP = aggpV := by
  have h0 : rid_lookup (Name (string% "free")) (callee_attrs aggpP) = some ([], [[]]) := rfl
  have h1 : rid_lookup (Name (string% "h0")) (callee_attrs aggpP) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "h1")) (callee_attrs aggpP) = some ([], [[]]) := rfl
  have h6 : rid_lookup (Name (string% "main")) (callee_attrs aggpP) = some ([], []) := rfl
  have h7 : rid_lookup (Name (string% "malloc")) (callee_attrs aggpP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs aggpP = C at h0 h1 h2 h6 h7 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2 h6 h7
  simp [h0, h1, h2, h6, h7, aggpP, aggpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, rid_lookup,
    RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons, fnCall_tI, fnCall_tP, fnCall_tF, Equiv.Corr.typ_to_dtyp_Array,
    Equiv.Corr.typ_to_dtyp_Struct, Equiv.Corr.typ_to_dtyp_VecI, aggp_tVoid]
end lowerAggp

/-! ## Premises -/

theorem inF4_aggp : Equiv.Fragment.InF4 aggpP := by decide +kernel
/-- **Outside tier (i)**: the program fails `scalarParamsD` (`@h0`'s `<2 x i32>`, `@h1`'s `[4 x i16]`). -/
theorem not_scalarParams_aggp : Equiv.Corr.scalarParamsD aggpP = false := by decide +kernel
theorem aggParams_aggp : Equiv.Corr.aggParamsD aggpP = true := by decide +kernel
theorem fnIdx_aggp_h1 : fnIdx aggpM "h1" = some 1 := by decide +kernel
theorem corrP_aggp : Equiv.Corr.CorrP aggpP aggpM :=
  ⟨lower_aggp ▸ Equiv.Corr.corr?_sound' (by decide +kernel), Equiv.Corr.protoRel?_sound (by decide +kernel)⟩
/-- Entry maps exist at every oracle. -/
theorem entryMap_aggp (o : FVM.Orc) : ∃ μ0, EntryMap aggpP aggpM o μ0 :=
  Equiv.Whole.FnF4Examples.entryMap_F4 _ _ inF4_aggp corrP_aggp o

/-- `ArgsRel` at `[4 x i16]` for `@main`'s argument, at every map. -/
theorem argsRel_h1 (ι : PtrMap) : ArgsRel ι argsV [.arr 4 (.int 16)] argsL := by
  refine ⟨rfl, rfl, ?_⟩
  intro j x t v hx ht hv
  match j, hx, ht, hv with
  | 0, hx, ht, hv =>
    cases hx; cases ht; cases hv
    refine ⟨.arr 4 _ _ (.int 16), ?_⟩
    apply Equiv.Bridge.valRel?_sound
    simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?]
    decide +kernel

/-- The mutated arguments (lane 0 is `5`) are related to each other at every map: the mutation
keeps the premise `ArgsRel` and changes only the run. -/
theorem argsRel_m5 (ι : PtrMap) : ArgsRel ι argsV5 [.arr 4 (.int 16)] argsL5 := by
  refine ⟨rfl, rfl, ?_⟩
  intro j x t v hx ht hv
  match j, hx, ht, hv with
  | 0, hx, ht, hv =>
    cases hx; cases ht; cases hv
    refine ⟨.arr 4 _ _ (.int 16), ?_⟩
    apply Equiv.Bridge.valRel?_sound
    simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?]
    decide +kernel

/-- The original Vellvm argument and the mutated LLVM2Lean argument are related at no map. -/
theorem not_argsRel_V_L5 (ι : PtrMap) : ¬ ArgsRel ι argsV [.arr 4 (.int 16)] argsL5 := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, hv⟩ := h 0 _ _ _ rfl rfl rfl
  have h' := Equiv.Bridge.valRel?_complete hv
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- `@h1` is an `ArgsCall` (but not a `ScalarParamsCall`) returning `[4 x i16]`. -/
theorem argsCall_aggp_h1 : ∃ fn, aggpM.funcs[1]? = some fn ∧ ArgsCall fn ∧ ¬ ScalarParamsCall fn ∧
    Equiv.Bridge.TyRel a4i16 fn.ty.ret ∧ fn.ty.params = [.arr 4 (.int 16)] := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, aggpM.funcs[1]? = some fn ∧
      fn.ty = ⟨[.arr 4 (.int 16)], .arr 4 (.int 16), false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ArgsCall ScalarParamsCall; rw [hty]
  refine ⟨⟨?_, rfl⟩, ?_, .arr 4 _ _ (.int 16), rfl⟩
  · intro t ht; simp at ht; subst ht; rfl
  · rintro ⟨h, -⟩
    obtain ⟨w, hw⟩ := h _ List.mem_cons_self
    cases hw

/-- The call's arguments are related at every entry map. -/
theorem argsRelEntry_aggp_h1 : ∃ fn, aggpM.funcs[1]? = some fn ∧
    ArgsRelEntry aggpP aggpM argsV fn.ty.params argsL := by
  obtain ⟨fn, h, -, -, -, hp⟩ := argsCall_aggp_h1
  exact ⟨fn, h, fun o μ0 _ _ => hp ▸ argsRel_h1 μ0.ι⟩

/-! ## Both sides -/

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@h1([4 x i16] [2, -32767, 3, 32051])` at `Orc.zero` returns
`[2, -32767, 16, 8]` (evaluated in the kernel, through the three calls of `@h0`). -/
theorem run_h1_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} aggpM 1 argsL FVM.Orc.zero =
      .ret evs (.ok (.ret (lA 2 (-32767) 16 8)), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The mutated call (lane 0 of the argument is `5`) returns `[5, -32767, 16, 8]` (kernel). -/
theorem run_h1_m5_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} aggpM 1 argsL5 FVM.Orc.zero =
      .ret evs (.ok (.ret (lA 5 (-32767) 16 8)), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

section obsAggp
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000 in
set_option maxHeartbeats 32000000 in
/-- Vellvm's call `@h1([4 x i16] [2, -32767, 3, 32051])` returns `[2, -32767, 16, 8]`, with no output
(by `vstep`, through the three calls of `@h0` and both callees' `alloca`s, stores and loads). -/
theorem obs_h1 : ObsV (runVCall aggpP a4i16 "h1" argsV) (.fin {} (.ret (vA 2 (-32767) 16 8))) := by
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [aggpP] []))) = aggpV from lower_aggp,
    aggpV, vagg, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind, Std.TreeMap.maxKey?_eq_getLast?_keys]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]
end obsAggp

/-- The two results are related at `[4 x i16]`, lane by lane. -/
theorem valRel_h1 (ι : PtrMap) : ValRel ι a4i16 (vA 2 (-32767) 16 8) (lA 2 (-32767) 16 8) := by
  apply Equiv.Bridge.valRel?_sound
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?]
  decide +kernel

/-- **Mutation (lane 0)**: `[5, -32767, 16, 8]` is related to Vellvm's `[2, -32767, 16, 8]` at no
extension of any map. -/
theorem not_callRet_h1_m5 (μ0 : MemMap) :
    ¬ CallRet μ0 a4i16 (vA 2 (-32767) 16 8) (lA 5 (-32767) 16 8) := by
  rintro ⟨μ, -, h⟩
  have h' := Equiv.Bridge.valRel?_complete h
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- **The call results agree**: Vellvm's value and LLVM2Lean's `Orc.zero` value are related at
`[4 x i16]`, at every map. -/
theorem agree_h1_zero :
    ObsV (runVCall aggpP a4i16 "h1" argsV) (.fin {} (.ret (vA 2 (-32767) 16 8))) ∧
      (∃ evs st, LLVM2Lean.IR.runAt {} aggpM 1 argsL FVM.Orc.zero =
        .ret evs (.ok (.ret (lA 2 (-32767) 16 8)), st)) ∧
      ∀ ι, ValRel ι a4i16 (vA 2 (-32767) 16 8) (lA 2 (-32767) 16 8) :=
  ⟨obs_h1, run_h1_zero, valRel_h1⟩

/-- **Premise sensitivity (one argument lane)**: Vellvm's call on the original argument (`obs_h1`,
`[2, -32767, 16, 8]`) against LLVM2Lean's call with lane 0 changed to `5` (`[5, -32767, 16, 8]`, both
defined): `E1okCall` fails. Not a counterexample to the statement: `ArgsRelEntry` rejects this
argument pair (`not_argsRel_V_L5`). The premise-keeping mutation is `not_conclusion_h1_lane3`. -/
theorem not_e1ok_h1_m5 : ¬ E1okCall aggpP aggpM a4i16 "h1" argsV argsL5 := by
  rintro ⟨g, hg, oV, hV, hL⟩
  rw [fnIdx_aggp_h1] at hg; cases hg
  cases ObsV.unique hV obs_h1
  obtain ⟨μ0, -, hA⟩ := hL FVM.Orc.zero (libOk_zero aggpM "")
  obtain ⟨evs, st, hr⟩ := run_h1_m5_zero
  rw [hr] at hA
  simp only [ObsL] at hA
  split at hA
  · simp [Agree, End.Agree] at hA
  · simp only [Agree, End.Agree] at hA
    exact not_callRet_h1_m5 μ0 hA.2

/-- **Through the headline**: the new statement applies to this call of a program outside tier (i):
every premise but the run hypotheses is discharged here. Once `equiv_F4_call_aggp_stmt` is proved,
this gives `E1okCall` from `RunHypF4Call`. -/
theorem e1ok_h1_of_runHyp (H : equiv_F4_call_aggp_stmt) (hrun : RunHypF4Call aggpP a4i16 "h1" argsV) :
    E1okCall aggpP aggpM a4i16 "h1" argsV argsL := by
  obtain ⟨fn, hfn, hsc, -, hdt, -⟩ := argsCall_aggp_h1
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_aggp_h1
  rw [hfn] at hfn'; cases hfn'
  exact H aggpP aggpM inF4_aggp aggParams_aggp corrP_aggp "h1" 1 fn fnIdx_aggp_h1 hfn
    hsc a4i16 hdt argsV argsL hA hrun

/-! ## Mutation that keeps every premise true (rule 6, conclusion-level)

The object mutated is the **observation in the conclusion**, lane 3 of the returned array
(`8` → `9`); the program `aggpP`/`aggpM`, the callee, the arguments (`argsV`/`argsL`) and the run are
unchanged, so every premise of `equiv_F4_call_aggp_stmt` that `e1ok_h1_of_runHyp` discharges
(`inF4_aggp`, `aggParams_aggp`, `corrP_aggp`, `fnIdx_aggp_h1`, `argsCall_aggp_h1`,
`argsRelEntry_aggp_h1`) still holds. The mutated conclusion is false on both sides: Vellvm's call
does not observe `[2, -32767, 16, 9]` (`not_obsV_h1_lane3`), and LLVM2Lean's run at `Orc.zero` does not
agree with it under any entry map (`not_agree_h1_lane3`). So the conclusion pins every lane of
the result. -/

/-- Vellvm's call does not observe the mutated result `[2, -32767, 16, 9]` (its only observation is
`obs_h1`'s `[2, -32767, 16, 8]`). -/
theorem not_obsV_h1_lane3 :
    ¬ ObsV (runVCall aggpP a4i16 "h1" argsV) (.fin {} (.ret (vA 2 (-32767) 16 9))) := by
  intro h
  have e := ObsV.unique h obs_h1
  have hv : vA 2 (-32767) 16 9 = vA 2 (-32767) 16 8 := by
    injection e with _ e2; injection e2
  have hr := valRel_h1 Equiv.Bridge.PtrMap.empty
  rw [← hv] at hr
  have h' := Equiv.Bridge.valRel?_complete hr
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- `[2, -32767, 16, 9]` (Vellvm side, mutated) is related to LLVM2Lean's `[2, -32767, 16, 8]` under no
extension of any map. -/
theorem not_callRet_h1_lane3 (μ0 : MemMap) :
    ¬ CallRet μ0 a4i16 (vA 2 (-32767) 16 9) (lA 2 (-32767) 16 8) := by
  rintro ⟨μ, -, h⟩
  have h' := Equiv.Bridge.valRel?_complete h
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- **Mutated conclusion, premises unchanged**: LLVM2Lean's real call (`argsL`, `Orc.zero`) agrees
with the mutated observation `[2, -32767, 16, 9]` under no entry map. -/
theorem not_agree_h1_lane3 (μ0 : MemMap) :
    ¬ Agree (CallRet μ0 a4i16) (.fin {} (.ret (vA 2 (-32767) 16 9)))
      (ObsL (LLVM2Lean.IR.runAt {} aggpM 1 argsL FVM.Orc.zero)) := by
  intro hA
  obtain ⟨evs, st, hr⟩ := run_h1_zero
  rw [hr] at hA
  simp only [ObsL] at hA
  split at hA
  · simp [Agree, End.Agree] at hA
  · simp only [Agree, End.Agree] at hA
    exact not_callRet_h1_lane3 μ0 hA.2

/-- The conclusion of `equiv_F4_call_aggp_stmt` at this call, with the observation fixed to the mutated
`[2, -32767, 16, 9]`, is false (every premise unchanged). -/
theorem not_conclusion_h1_lane3 :
    ¬ ∀ o, LibOk aggpM "" o → ∃ μ0, EntryMap aggpP aggpM o μ0 ∧
      Agree (CallRet μ0 a4i16) (.fin {} (.ret (vA 2 (-32767) 16 9)))
        (ObsL (LLVM2Lean.IR.runAt {} aggpM 1 argsL o)) := by
  intro h
  obtain ⟨μ0, -, hA⟩ := h FVM.Orc.zero (libOk_zero aggpM "")
  exact not_agree_h1_lane3 μ0 hA

end Equiv.Whole.FnF4AggParamsExamples
