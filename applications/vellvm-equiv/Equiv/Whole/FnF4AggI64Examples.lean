import Equiv.Whole.FnF4Agg
import Equiv.Whole.FnF4Examples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6, tier (i): an `{i64}` return through a memory-using callee (F4ca-14)

The program is `data/fn-call/fn_call_agg14.ll`, a program of the development's
random generator (fragment F4ca, seed 14), verbatim apart from the first comment line (recorded
with Vellvm's `vellvm -i`). Its callee `@h0(i64 %a0) -> {i64}` (index 0) uses memory:
two `alloca`s with stores and loads, `malloc(8)`, `llvm.memcpy` from the constant `@g1`, a store
and a load through a `getelementptr`, and `free`. It returns
`insertvalue {i64} {i64 6034780217685171689}, i64 -15, 0`, that is `{i64 -15}`. `@main` calls it
as `@h0(i64 7)` (and at other arguments).

* **Premises**: `inF4_i64`, `scalarParams_i64`, `fnIdx_i64_h0`, `corrP_i64` (via `lower_i64`),
  `entryMap_i64`, `scalarParamsCall_i64_h0` (with `TyRel {i64}`).
* **Both sides, evaluated (not read from the source)**: LLVM2Lean's call `@h0(i64 7)` returns
  `.agg [i64 -15]` at `Orc.zero` (`run_h0_7_zero`, kernel); Vellvm's returns `{i64 -15}`
  (`obs_h0_7`, by `vstep` through `malloc`/`memcpy`/`free`, `memcpy_find`). The two are related at
  `{i64}` (`valRel_h0_7`), so the call results agree (`agree_h0_7_zero`).
* **Mutation (value, both sides defined)**: LLVM2Lean's `.agg [i64 -14]` is related to Vellvm's
  value under no map at or above the entry map (`not_callRet_h0_m14`).
* **Mutation (the initialiser's field, both sides defined)**: `.agg [i64 6034780217685171689]`,
  the `insertvalue` base the write replaces, is not related either (`not_valRel_h0_base`).
* **Mutation (shape)**: the bare leaf `i64 -15` is not related at `{i64}` (`not_valRel_h0_flat`).

Standard axioms only; no `native_decide`.
-/

namespace Equiv.Whole.FnF4AggI64Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Bridge (PtrMap ValRel MemMap)
open Equiv.Whole.RelEntry (ArgsRel)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `fn_call_agg14.ll` (Vellvm). -/
def i64P : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_agg14.ll.v.ast"
/-- `fn_call_agg14.ll` (LLVM2Lean). -/
def i64M : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_agg14.ll"

/-- `{i64}`. -/
abbrev s64 : dtyp := DTYPE_Struct false [DTYPE_Base (DTYPE_I 64)]
/-- Vellvm's `{i64 k}`. -/
abbrev vS (k : Z) : dvalue := DVALUE_Struct false [DVALUE_Base (DVALUE_I 64 (Integers.repr 64 k))]
/-- LLVM2Lean's `i64 k`. -/
abbrev lI64 (k : Int) : LLVM2Lean.IR.Val := .int 64 (.val (BitVec.ofInt 64 k))
/-- The Vellvm arguments `(i64 7)`. -/
abbrev argsV7 : List (dtyp × dvalue) :=
  [(DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I 64 (Integers.repr 64 7)))]
/-- The LLVM2Lean arguments `(i64 7)`. -/
abbrev argsL7 : List LLVM2Lean.IR.Val := [.int 64 (.val 7#64)]

/-! ## `fn_call_agg14.ll`, lowered -/

section lowerI64
set_option linter.unusedSimpArgs false
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4Examples (fnCall_tI fnCall_tP fnCall_tF)
set_option maxHeartbeats 4000000 in
/-- `fn_call_agg14.ll`, lowered (Vellvm). -/
noncomputable def i64V : VProg := vellvm_prog% "data/fn-call/fn_call_agg14.ll.v.ast"
theorem i64_tVoid (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lower_i64 : lower i64P = i64V := by
  have h0 : rid_lookup (Name (string% "free")) (callee_attrs i64P) = some ([], [[]]) := rfl
  have h1 : rid_lookup (Name (string% "h0")) (callee_attrs i64P) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs i64P) = some ([], [[], [], [], []]) := rfl
  have h6 : rid_lookup (Name (string% "main")) (callee_attrs i64P) = some ([], []) := rfl
  have h7 : rid_lookup (Name (string% "malloc")) (callee_attrs i64P) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs i64P = C at h0 h1 h2 h6 h7 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2 h6 h7
  simp [h0, h1, h2, h6, h7, i64P, i64V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, rid_lookup,
    RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons, fnCall_tI, fnCall_tP, fnCall_tF, Equiv.Corr.typ_to_dtyp_Array,
    Equiv.Corr.typ_to_dtyp_Struct, Equiv.Corr.typ_to_dtyp_VecI, i64_tVoid]
end lowerI64

/-! ## Premises -/

theorem inF4_i64 : Equiv.Fragment.InF4 i64P := by decide +kernel
theorem scalarParams_i64 : Equiv.Corr.scalarParamsD i64P = true := by decide +kernel
theorem fnIdx_i64_h0 : fnIdx i64M "h0" = some 0 := by decide +kernel
theorem corrP_i64 : Equiv.Corr.CorrP i64P i64M :=
  ⟨lower_i64 ▸ Equiv.Corr.corr?_sound' (by decide +kernel), Equiv.Corr.protoRel?_sound (by decide +kernel)⟩
/-- Entry maps exist at every oracle. -/
theorem entryMap_i64 (o : FVM.Orc) : ∃ μ0, EntryMap i64P i64M o μ0 :=
  Equiv.Whole.FnF4Examples.entryMap_F4 _ _ inF4_i64 corrP_i64 o

/-- `@h0` is a `ScalarParamsCall` returning `{i64}`. -/
theorem scalarParamsCall_i64_h0 : ∃ fn, i64M.funcs[0]? = some fn ∧ ScalarParamsCall fn ∧
    Equiv.Bridge.TyRel s64 fn.ty.ret ∧ ∀ ι, ArgsRel ι argsV7 fn.ty.params argsL7 := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, i64M.funcs[0]? = some fn ∧
      fn.ty = ⟨[.int 64], .struct false [.int 64], false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ScalarParamsCall; rw [hty]
  refine ⟨⟨?_, rfl⟩, .struct false _ _ (.cons (.int 64) .nil), fun ι => ⟨rfl, rfl, ?_⟩⟩
  · intro t ht; simp at ht; exact ⟨64, ht⟩
  · intro j a t v ha ht hv
    match j, ha, ht, hv with
    | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 64, .int 64 _⟩

/-! ## Both sides -/

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@h0(i64 7)` at `Orc.zero` returns `{i64 -15}` (evaluated in the kernel,
through the callee's `malloc`, `memcpy` and `free`). -/
theorem run_h0_7_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} i64M 0 argsL7 FVM.Orc.zero = .ret evs (.ok (.ret (.agg [lI64 (-15)])), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- Vellvm's intrinsic table finds `memcpy` for the program's overloaded name. -/
theorem memcpy_find :
    Rocqlib.option_map Prod.snd (List.find? (fun (x : (_ × Bool) ×
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family) =>
      Vellvm.Semantics.IntrinsicsDefinitions.names_intrinsic x.1.snd x.1.fst
        (string% "memcpy.p0.p0.i64")) Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_table) =
      some .Intr_memcpy := by rfl
section obsI64
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000 in
set_option maxHeartbeats 16000000 in
/-- Vellvm's call `@h0(i64 7)` returns `{i64 -15}`, with no output (by `vstep`, through the
callee's `alloca`s, `malloc`, `llvm.memcpy` and `free`). -/
theorem obs_h0_7 : ObsV (runVCall i64P s64 "h0" argsV7) (.fin {} (.ret (vS (-15)))) := by
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [i64P] []))) = i64V from lower_i64,
    i64V, vagg, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind, memcpy_find,
    Vellvm.Semantics.Implementations.Memory.handle_memcpy, Vellvm.Semantics.Implementations.Memory.handle_memtransfer,
    Vellvm.Semantics.Implementations.Memory.memcpy, Vellvm.Semantics.Interfaces.Pointer.no_overlap]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]
end obsI64

/-- The two results are related at `{i64}`. -/
theorem valRel_h0_7 (ι : PtrMap) : ValRel ι s64 (vS (-15)) (.agg [lI64 (-15)]) := by
  apply Equiv.Bridge.valRel?_sound
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelFields?, Equiv.Bridge.baseRel?]
  decide +kernel

/-- **The call results agree**: Vellvm's value and LLVM2Lean's `Orc.zero` value are related at
`{i64}`, at every map. -/
theorem agree_h0_7_zero :
    ObsV (runVCall i64P s64 "h0" argsV7) (.fin {} (.ret (vS (-15)))) ∧
      (∃ evs st, LLVM2Lean.IR.runAt {} i64M 0 argsL7 FVM.Orc.zero = .ret evs (.ok (.ret (.agg [lI64 (-15)])), st)) ∧
      ∀ ι, ValRel ι s64 (vS (-15)) (.agg [lI64 (-15)]) :=
  ⟨obs_h0_7, run_h0_7_zero, valRel_h0_7⟩

/-! ## Mutations (both sides defined) -/

/-- **Mutation (value)**: `{i64 -14}` is related to Vellvm's `{i64 -15}` under no map. -/
theorem not_callRet_h0_m14 (μ0 : MemMap) : ¬ CallRet μ0 s64 (vS (-15)) (.agg [lI64 (-14)]) := by
  rintro ⟨μ, -, h⟩
  have h' := Equiv.Bridge.valRel?_complete h
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelFields?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- **Mutation (the initialiser's field)**: the `insertvalue` base `{i64 6034780217685171689}` is not
related to Vellvm's result. -/
theorem not_valRel_h0_base (ι : PtrMap) : ¬ ValRel ι s64 (vS (-15)) (.agg [lI64 6034780217685171689]) := by
  intro h
  have h' := Equiv.Bridge.valRel?_complete h
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelFields?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- **Mutation (shape)**: the bare leaf `i64 -15` is not related at `{i64}`. -/
theorem not_valRel_h0_flat (ι : PtrMap) : ¬ ValRel ι s64 (vS (-15)) (lI64 (-15)) := by
  intro h; cases h

end Equiv.Whole.FnF4AggI64Examples
