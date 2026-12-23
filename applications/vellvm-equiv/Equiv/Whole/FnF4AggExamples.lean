import Equiv.Whole.FnF4Agg
import Equiv.Whole.FnF4Examples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6 for the per-call F4 statements with aggregate returns

**Status: proved, no `sorry`, 3 standard axioms.** The premises (`corrP_agg` via `lower_agg`,
`runHyp_h0_1`), the Vellvm run (`obs_h0_1`, by `vstep`) and the facts evaluated in the kernel are
proved; the consequences of the headline go through `equiv_F4_call_agg` (proved). The
vector-return and `{i64}` instances are in `FnF4AggVecExamples` and `FnF4AggI64Examples`.

The program is `data/fn-call/fn_call_agg.ll`, a program of the development's
random generator (fragment F4ca, seed 1084), verbatim apart from the first comment line (recorded
with Vellvm's `vellvm -i`). Its callees:

* `@h0(i4 %a0) -> {i16}` (index 0): `zext`s its argument (unused) and returns
  `insertvalue {i16} {i16 -2}, i16 2781, 0`, that is `{i16 2781}`. No memory instruction, no call.
* `@h1(i12 %a0) -> {i16, i32}` (index 1): allocas, calls `@h0`, and returns `{i16 -32768, i32 -6}`.

* **Instance (`equiv_F4_call_agg`)**: `@h0(i4 1)`, as `@main` calls it. The premises hold
  (`inF4_agg`, `scalarParams_agg`, `corrP_agg`, `fnIdx_agg_h0`, `scalarParamsCall_agg_h0` with
  `TyRel {i16}`, `argsRelEntry_h0_1`, `runHyp_h0_1`). Vellvm's call returns `{i16 2781}`
  (`obs_h0_1`); LLVM2Lean's returns `.agg [i16 2781]` at `Orc.zero`, evaluated in the kernel
  (`run_h0_1_zero`). They agree at every `LibOk` oracle (`agree_h0_1`, through the headline).
  Entry maps exist (`entryMap_agg`), so `ArgsRelEntry` is not vacuous.
* **Instance, two fields (not only one-field structs)**: `@h1` is a `ScalarParamsCall`
  with `TyRel {i16, i32}` (`scalarParamsCall_agg_h1`), and LLVM2Lean's `@h1(i12 13)` returns
  `.agg [i16 -32768, i32 -6]` (`run_h1_13_zero`, kernel).
* **Mutation (value, relation-level)**: Vellvm's `{i16 2781}` against an LLVM2Lean `{i16 2780}`:
  no map relates them (`not_callRet_h0_2780`), so the conclusion pins the field's value.
* **Mutation (value, run-level)**: `fn_call_agg_m2780.ll` edits that one constant of `@h0`; its
  LLVM2Lean run (kernel, `{i16 2780}`) against Vellvm's `obs_h0_1` falsifies `E1okCall`
  (`not_e1ok_h0_m2780`), as `not_e1ok_rd_wild` does in `FnF4PtrExamples`.
* **Mutation (field order, relation-level)**: `@h1`'s Vellvm value `{i16 -32768, i32 -6}` against
  LLVM2Lean's fields swapped, `.agg [i32 -6, i16 -32768]`: not related (`not_valRel_h1_swap`), so the
  conclusion pins the field order, not only the multiset of leaves.
* **Mutation (shape, relation-level)**: Vellvm's `{i16 2781}` against LLVM2Lean's bare `i16 2781` (an aggregate
  flattened to its leaf): not related (`not_valRel_h0_flat`).
-/

namespace Equiv.Whole.FnF4AggExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)
open Equiv.Whole.RelEntry (ArgsRel)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `fn_call_agg.ll` (Vellvm). -/
def aggP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_agg.ll.v.ast"
/-- `fn_call_agg.ll` (LLVM2Lean). -/
def aggM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_agg.ll"

/-- `{i16}`. -/
abbrev s16 : dtyp := DTYPE_Struct false [DTYPE_Base (DTYPE_I 16)]
/-- `{i16, i32}`. -/
abbrev s16_32 : dtyp := DTYPE_Struct false [DTYPE_Base (DTYPE_I 16), DTYPE_Base (DTYPE_I 32)]
/-- Vellvm's `i16 k`. -/
abbrev vI16 (k : Z) : dvalue := DVALUE_Base (DVALUE_I 16 (Integers.repr 16 k))
/-- Vellvm's `i32 k`. -/
abbrev vI32 (k : Z) : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 k))
/-- Vellvm's `{i16 2781}`. -/
abbrev vS2781 : dvalue := DVALUE_Struct false [vI16 2781]
/-- Vellvm's `{i16 -32768, i32 -6}`. -/
abbrev vH1 : dvalue := DVALUE_Struct false [vI16 (-32768), vI32 (-6)]
/-- The Vellvm arguments `(i4 1)`. -/
abbrev argsV1 : List (dtyp × dvalue) :=
  [(DTYPE_Base (DTYPE_I 4), DVALUE_Base (DVALUE_I 4 (Integers.repr 4 1)))]
/-- The LLVM2Lean arguments `(i4 1)`. -/
abbrev argsL1 : List LLVM2Lean.IR.Val := [.int 4 (.val 1#4)]
/-- The LLVM2Lean arguments `(i12 13)`. -/
abbrev argsL13 : List LLVM2Lean.IR.Val := [.int 12 (.val 13#12)]

/-! ## `fn_call_agg.ll`, lowered -/

section lowerAgg
set_option linter.unusedSimpArgs false
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4Examples (fnCall_tI fnCall_tP fnCall_tF)
/-- `fn_call_agg.ll`, lowered (Vellvm). -/
def aggV : VProg := vellvm_prog% "data/fn-call/fn_call_agg.ll.v.ast"
theorem agg_tVoid (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lower_agg : lower aggP = aggV := by
  have h0 : rid_lookup (Name (string% "free")) (callee_attrs aggP) = some ([], [[]]) := rfl
  have h1 : rid_lookup (Name (string% "h0")) (callee_attrs aggP) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "h1")) (callee_attrs aggP) = some ([], [[]]) := rfl
  have h3 : rid_lookup (Name (string% "h2")) (callee_attrs aggP) = some ([], [[], []]) := rfl
  have h4 : rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs aggP) = some ([], [[], [], [], []]) := rfl
  have h5 : rid_lookup (Name (string% "llvm.memmove.p0.p0.i64")) (callee_attrs aggP) = some ([], [[], [], [], []]) := rfl
  have h6 : rid_lookup (Name (string% "main")) (callee_attrs aggP) = some ([], []) := rfl
  have h7 : rid_lookup (Name (string% "malloc")) (callee_attrs aggP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs aggP = C at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2 h3 h4 h5 h6 h7
  simp [h0, h1, h2, h3, h4, h5, h6, h7, aggP, aggV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, rid_lookup,
    RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons, fnCall_tI, fnCall_tP, fnCall_tF, Equiv.Corr.typ_to_dtyp_Array,
    Equiv.Corr.typ_to_dtyp_Struct, Equiv.Corr.typ_to_dtyp_VecI, agg_tVoid]
end lowerAgg

/-! ## Premises -/

theorem inF4_agg : Equiv.Fragment.InF4 aggP := by decide +kernel
theorem scalarParams_agg : Equiv.Corr.scalarParamsD aggP = true := by decide +kernel
theorem fnIdx_agg_h0 : fnIdx aggM "h0" = some 0 := by decide +kernel
theorem fnIdx_agg_h1 : fnIdx aggM "h1" = some 1 := by decide +kernel
/-- `CorrP`: `lower aggP = aggV` (`lower_agg`), then the checkers. -/
theorem corrP_agg : Equiv.Corr.CorrP aggP aggM :=
  ⟨lower_agg ▸ Equiv.Corr.corr?_sound' (by decide +kernel), Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

theorem scalarParamsCall_agg_h0 : ∃ fn, aggM.funcs[0]? = some fn ∧ ScalarParamsCall fn ∧
    Equiv.Bridge.TyRel s16 fn.ty.ret ∧ ∀ ι, ArgsRel ι argsV1 fn.ty.params argsL1 := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, aggM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.int 4], .struct false [.int 16], false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ScalarParamsCall; rw [hty]
  refine ⟨⟨?_, rfl⟩, .struct false _ _ (.cons (.int 16) .nil), fun ι => ⟨rfl, rfl, ?_⟩⟩
  · intro t ht; simp at ht; exact ⟨4, ht⟩
  · intro j a t v ha ht hv
    match j, ha, ht, hv with
    | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 4, .int 4 _⟩

theorem scalarParamsCall_agg_h1 : ∃ fn, aggM.funcs[1]? = some fn ∧ ScalarParamsCall fn ∧
    Equiv.Bridge.TyRel s16_32 fn.ty.ret := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, aggM.funcs[1]? = some fn ∧
      fn.ty = ⟨[.int 12], .struct false [.int 16, .int 32], false⟩ := by
    refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ScalarParamsCall; rw [hty]
  refine ⟨⟨?_, rfl⟩, .struct false _ _ (.cons (.int 16) (.cons (.int 32) .nil))⟩
  intro t ht; simp at ht; exact ⟨12, ht⟩

/-- The arguments are related at every entry map (integers: the map plays no role). -/
theorem argsRelEntry_h0_1 : ∃ fn, aggM.funcs[0]? = some fn ∧
    ArgsRelEntry aggP aggM argsV1 fn.ty.params argsL1 := by
  obtain ⟨fn, h, -, -, hr⟩ := scalarParamsCall_agg_h0
  exact ⟨fn, h, fun _ μ0 _ _ => hr μ0.ι⟩

/-- Entry maps exist at every oracle. -/
theorem entryMap_agg (o : FVM.Orc) : ∃ μ0, EntryMap aggP aggM o μ0 :=
  Equiv.Whole.FnF4Examples.entryMap_F4 _ _ inF4_agg corrP_agg o

/-! ### `runHyp_h0_1`: the three positions of `@h0`'s run (`zext`, `insertvalue`, `ret`) -/

namespace H0RH
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
open Equiv.Whole.FnF4Examples.SetpH (vstep4_drop vstep4_ret_nil)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000

def h0Df : definition dtyp (cfg dtyp) := aggV.m_definitions[0]!
def h0B0 : block dtyp := (blks (df_instrs h0Df))[0]!
theorem fdefs : aggV.m_definitions =
    [h0Df, aggV.m_definitions[1]!, aggV.m_definitions[2]!, aggV.m_definitions[3]!] := rfl

theorem h0_unique (d : definition dtyp (cfg dtyp)) (hd : d ∈ (Equiv.Corr.lower aggP).m_definitions)
    (hn : dc_name (df_prototype d) = Name (string.ofString "h0")) : d = h0Df := by
  rw [lower_agg, fdefs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hn (by decide +kernel)
  · exact absurd hn (by decide +kernel)
  · exact absurd hn (by decide +kernel)

theorem h0Facts : RM.find (init (df_instrs h0Df)) (ocfg_map (blks (df_instrs h0Df))) = some h0B0 ∧
    ∃ iZ iI, h0B0.blk_code = [iZ, iI] ∧
      Equiv.Whole.FnF4RunHypNoMem.quietI iZ = true ∧ isCall iZ = false ∧ libIntr? iZ = none ∧
      (∀ F s s' l l', logAfter F iZ s s' l l' → l' = l) ∧
      Equiv.Whole.FnF4RunHypNoMem.quietI iI = true ∧ isCall iI = false ∧ libIntr? iI = none ∧
      (∀ F s s' l l', logAfter F iI s s' l l' → l' = l) ∧
    ∃ iid dt op mdT, h0B0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, _, _, rfl, rfl, rfl, rfl, fun _ _ _ _ _ h => h, rfl, rfl, rfl, fun _ _ _ _ _ h => h,
    _, _, _, _, rfl⟩

/-- Every `Reach4Call` position of `@h0(i4 1)` has a quiet, non-call head (or no head). -/
theorem reach_facts (F : FTab) (x : VPos) (hx : Reach4Call aggP s16 "h0" argsV1 F x) :
    ∀ i c, x.top.code = i :: c → Equiv.Whole.FnF4RunHypNoMem.quietI i = true ∧ isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, -, -⟩ := hx
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb0, -, -, -, rfl⟩ := hE
  cases h0_unique df hdf hn
  obtain ⟨hfind, iZ, iI, hcode, hqZ, hcZ, hlZ, hlaZ, hqI, hcI, hlI, hlaI, iid, dt, op, mdT, hterm⟩ := h0Facts
  rw [hfind] at hb0; cases hb0
  have hc0 : (entryFrm h0Df h0B0 (some va)).code = [iZ, iI] := hcode
  cases hS with
  | refl =>
    intro i c h
    have h' : (entryFrm h0Df h0B0 (some va)).code = i :: c := h
    rw [hc0] at h'; cases h'; exact ⟨hqZ, hcZ⟩
  | step h1 hs =>
  obtain ⟨s1, rfl, -⟩ := vstep4_drop hc0 hcZ hlZ (hlaZ F) h1
  cases hs with
  | refl => intro i c h; cases h; exact ⟨hqI, hcI⟩
  | step h2 hs =>
  obtain ⟨s2, rfl, -⟩ := vstep4_drop rfl hcI hlI (hlaI F) h2
  cases hs with
  | refl => intro i c h; exact absurd h (by simp)
  | step h3 _ => exact absurd h3 (vstep4_ret_nil rfl iid dt op mdT hterm)
end H0RH

open H0RH in
/-- The run hypotheses hold for `@h0(i4 1)` (no memory instruction, no call): every position's head
is quiet (`FnF4RunHypNoMem.quiet_clauses`) and not a call (so no `BadPutsByte`). -/
theorem runHyp_h0_1 : RunHypF4Call aggP s16 "h0" argsV1 := by
  have k := fun F x (h : Reach4Call aggP s16 "h0" argsV1 F x) =>
    Equiv.Whole.FnF4RunHypNoMem.quiet_clauses (Equiv.Corr.lower aggP) F x
      (fun i c hc => (reach_facts F x h i c hc).1)
  refine ⟨fun F x h => (k F x h).1, fun F x h => (k F x h).2.1, fun F x h => (k F x h).2.2.1,
    fun F x h => ?_, fun F x h => (k F x h).2.2.2.1, fun F x h => (k F x h).2.2.2.2⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩
  have := (reach_facts F x h _ _ hc).2; simp [Equiv.Whole.RunHypF3.isCall] at this

/-! ## Instance -/

section obsAgg
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Equiv.Whole Equiv.Whole.FnF4
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's call `@h0(i4 1)` returns `{i16 2781}`, with no output (by `vstep`). -/
theorem obs_h0_1 : ObsV (runVCall aggP s16 "h0" argsV1) (.fin {} (.ret vS2781)) := by
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [aggP] []))) = aggV from lower_agg,
    aggV, vagg, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]
end obsAgg

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@h0(i4 1)` at `Orc.zero` returns `{i16 2781}` (evaluated in the kernel). -/
theorem run_h0_1_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} aggM 0 argsL1 FVM.Orc.zero =
      .ret evs (.ok (.ret (.agg [.int 16 (.val 2781#16)])), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- **Instance**: LLVM2Lean's call `@h0(i4 1)` agrees with Vellvm's `{i16 2781}` at every `LibOk`
oracle (`equiv_F4_call_agg` with the premises above). -/
theorem agree_h0_1 (o : FVM.Orc) (ho : LibOk aggM "" o) :
    ∃ μ0, EntryMap aggP aggM o μ0 ∧ Agree (CallRet μ0 s16) (.fin {} (.ret vS2781))
      (ObsL (LLVM2Lean.IR.runAt {} aggM 0 argsL1 o)) := by
  obtain ⟨fn, hfn, hsc, hdt, -⟩ := scalarParamsCall_agg_h0
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_h0_1
  rw [hfn] at hfn'; cases hfn'
  obtain ⟨g, hg, oV, hV, hL⟩ := equiv_F4_call_agg aggP aggM inF4_agg scalarParams_agg corrP_agg
    "h0" 0 fn fnIdx_agg_h0 hfn hsc s16 hdt argsV1 argsL1 hA runHyp_h0_1
  rw [fnIdx_agg_h0] at hg; cases hg
  cases ObsV.unique hV obs_h0_1
  exact hL o ho

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@h1(i12 13)` at `Orc.zero` returns `{i16 -32768, i32 -6}` (kernel). -/
theorem run_h1_13_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} aggM 1 argsL13 FVM.Orc.zero =
      .ret evs (.ok (.ret (.agg [.int 16 (.val 32768#16), .int 32 (.val (BitVec.ofInt 32 (-6)))])), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-! ## Mutations -/

/-- **Mutation (value)**: Vellvm's `{i16 2781}` and LLVM2Lean's `{i16 2780}` are related at no
extension of any map. -/
theorem not_callRet_h0_2780 (μ0 : MemMap) :
    ¬ CallRet μ0 s16 vS2781 (.agg [.int 16 (.val 2780#16)]) := by
  rintro ⟨μ, -, h⟩
  have h' := Equiv.Bridge.valRel?_complete h
  simp [Equiv.Bridge.valRel?, Equiv.Bridge.valRelFields?, Equiv.Bridge.baseRel?] at h'
  have e := eq_of_heq h'
  injection e with e
  have := congrArg BitVec.toNat e
  revert this; decide +kernel

/-- `fn_call_agg_m2780.ll`: `fn_call_agg.ll` with one constant of `@h0` edited (`i16 2781` → `i16 2780`). -/
def aggM2780 : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_agg_m2780.ll"

theorem fnIdx_m2780_h0 : fnIdx aggM2780 "h0" = some 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The mutated `@h0(i4 1)` returns `{i16 2780}` at `Orc.zero` (kernel). -/
theorem run_m2780_h0_1_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} aggM2780 0 argsL1 FVM.Orc.zero =
      .ret evs (.ok (.ret (.agg [.int 16 (.val 2780#16)])), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- **Mutation (value, run-level)**: Vellvm's `@h0(i4 1)` on the original program (`obs_h0_1`,
`{i16 2781}`) against LLVM2Lean's run of the one-constant mutant (`{i16 2780}`, both defined): the
headline's conclusion `E1okCall` fails. -/
theorem not_e1ok_h0_m2780 : ¬ E1okCall aggP aggM2780 s16 "h0" argsV1 argsL1 := by
  rintro ⟨g, hg, oV, hV, hL⟩
  rw [fnIdx_m2780_h0] at hg; cases hg
  cases ObsV.unique hV obs_h0_1
  obtain ⟨μ0, -, hA⟩ := hL FVM.Orc.zero (libOk_zero aggM2780 "")
  obtain ⟨evs, st, hr⟩ := run_m2780_h0_1_zero
  rw [hr] at hA
  simp only [ObsL] at hA
  split at hA
  · simp [Agree, End.Agree, L.finish] at hA
  · simp only [Agree, End.Agree] at hA
    exact not_callRet_h0_2780 μ0 hA.2

/-- **Mutation (field order)**: `@h1`'s `{i16 -32768, i32 -6}` and the swapped LLVM2Lean
`.agg [i32 -6, i16 -32768]` are not related. -/
theorem not_valRel_h1_swap (ι : PtrMap) :
    ¬ ValRel ι s16_32 vH1 (.agg [.int 32 (.val (BitVec.ofInt 32 (-6))), .int 16 (.val 32768#16)]) := by
  intro h
  have h' := Equiv.Bridge.valRel?_complete h
  simp [Equiv.Bridge.valRel?, Equiv.Bridge.valRelFields?, Equiv.Bridge.baseRel?] at h'

/-- **Mutation (shape)**: `{i16 2781}` is not related to the bare leaf `i16 2781`. -/
theorem not_valRel_h0_flat (ι : PtrMap) : ¬ ValRel ι s16 vS2781 (.int 16 (.val 2781#16)) := by
  intro h; cases h

end Equiv.Whole.FnF4AggExamples
