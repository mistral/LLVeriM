import Equiv.Whole.FnF4Agg
import Equiv.Whole.FnF4Examples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6, tier (i): a vector return

The program is `data/fn-call/fn_call_vec.ll`, a program of the development's
random generator (fragment F4ca, seed 315), verbatim apart from the first comment line (recorded
with Vellvm's `vellvm -i`). Its callee `@h0(i1 %a0, i116 %a1) -> <3 x i8>` (index 0)
has no memory instruction and no call; it returns
`trunc <3 x i65> <i65 3, i65 0, i65 -1> to <3 x i8>`, that is `<i8 3, i8 0, i8 -1>`. `@main`
calls it as `@h0(i1 true, i116 -1)`.

* **Premises**: `inF4_vec`, `scalarParams_vec`, `fnIdx_vec_h0`, `corrP_vec` (via `lower_vec`),
  `entryMap_vec`, `scalarParamsCall_vec_h0` (with
  `TyRel <3 x i8>`: `ScalarParamsCall` accepts the vector return, and `TyRel.vec` relates it).
* **Both sides, evaluated**: LLVM2Lean's call returns `.vec [i8 3, i8 0, i8 255]` at `Orc.zero`
  (`run_h0_vec_zero`, kernel); Vellvm's call returns `<i8 3, i8 0, i8 -1>` (`obs_h0_vec`, by
  `vstep`). The two are related at the vector type (`valRel_h0_vec`), so the call results agree
  (`agree_h0_vec_zero`).
* **Mutation (lane order, both sides defined)**: LLVM2Lean's lanes reversed,
  `.vec [i8 255, i8 0, i8 3]`, are related to Vellvm's value at no map (`not_valRel_h0_vec_rev`).
* **Mutation (lane value)**: `.vec [i8 3, i8 1, i8 255]` is not related either
  (`not_valRel_h0_vec_lane1`).
* **Mutation (shape)**: the same leaves as an aggregate, `.agg [...]`, are not related
  (`not_valRel_h0_vec_agg`).

* **Through the headline**: `runHyp_h0_vec` (quiet callee) and `agree_h0_vec`,
  `equiv_F4_call_agg` at `<3 x i8>` at every `LibOk` oracle.

Standard axioms only; no `native_decide`.
-/

namespace Equiv.Whole.FnF4AggVecExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Bridge (PtrMap ValRel MemMap)
open Equiv.Whole.RelEntry (ArgsRel)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `fn_call_vec.ll` (Vellvm). -/
def vecP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_vec.ll.v.ast"
/-- `fn_call_vec.ll` (LLVM2Lean). -/
def vecM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_vec.ll"

/-- `<3 x i8>`. -/
abbrev v3i8 : dtyp := DTYPE_Array true 3 (DTYPE_Base (DTYPE_I 8))
/-- Vellvm's `i8 k`. -/
abbrev vI8 (k : Z) : dvalue := DVALUE_Base (DVALUE_I 8 (Integers.repr 8 k))
/-- Vellvm's `<i8 3, i8 0, i8 -1>`. -/
abbrev vVec : dvalue := DVALUE_Array true [vI8 3, vI8 0, vI8 (-1)]
/-- LLVM2Lean's `i8 k`. -/
abbrev lI8 (k : Nat) : LLVM2Lean.IR.Val := .int 8 (.val (BitVec.ofNat 8 k))
/-- LLVM2Lean's `<i8 3, i8 0, i8 -1>`. -/
abbrev lVec : LLVM2Lean.IR.Val := .vec [lI8 3, lI8 0, lI8 255]
/-- The Vellvm arguments `(i1 true, i116 -1)`, as `@main` passes them. -/
abbrev argsV : List (dtyp × dvalue) :=
  [(DTYPE_Base (DTYPE_I 1), DVALUE_Base (DVALUE_I 1 (Integers.repr 1 1))),
   (DTYPE_Base (DTYPE_I 116), DVALUE_Base (DVALUE_I 116 (Integers.repr 116 (-1))))]
/-- The LLVM2Lean arguments `(i1 true, i116 -1)`. -/
abbrev argsL : List LLVM2Lean.IR.Val :=
  [.int 1 (.val 1#1), .int 116 (.val (BitVec.ofInt 116 (-1)))]

/-! ## `fn_call_vec.ll`, lowered -/

section lowerVec
set_option linter.unusedSimpArgs false
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4Examples (fnCall_tI fnCall_tP fnCall_tF)
/-- `fn_call_vec.ll`, lowered (Vellvm). -/
def vecV : VProg := vellvm_prog% "data/fn-call/fn_call_vec.ll.v.ast"
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem vec_tV (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]; rfl
theorem vec_tVoid (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lower_vec : lower vecP = vecV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs vecP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "h0")) (callee_attrs vecP) = some ([], [[], []]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs vecP) = some ([], [[], [], [], []]) := rfl
  have h3 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memset.p0.i64")) (callee_attrs vecP) = some ([], [[], [], [], []]) := rfl
  have h4 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs vecP) = some ([], []) := rfl
  have h5 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs vecP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs vecP = C at h0 h1 h2 h3 h4 h5 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2 h3 h4 h5
  simp [h0, h1, h2, h3, h4, h5, vecP, vecV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons, fnCall_tI, fnCall_tP, fnCall_tF, Equiv.Corr.typ_to_dtyp_Array, vec_tV, vec_tVoid]
end lowerVec

/-! ## Premises -/

theorem inF4_vec : Equiv.Fragment.InF4 vecP := by decide +kernel
theorem scalarParams_vec : Equiv.Corr.scalarParamsD vecP = true := by decide +kernel
theorem fnIdx_vec_h0 : fnIdx vecM "h0" = some 0 := by decide +kernel
theorem corrP_vec : Equiv.Corr.CorrP vecP vecM :=
  ⟨lower_vec ▸ Equiv.Corr.corr?_sound' (by decide +kernel), Equiv.Corr.protoRel?_sound (by decide +kernel)⟩
/-- Entry maps exist at every oracle. -/
theorem entryMap_vec (o : FVM.Orc) : ∃ μ0, EntryMap vecP vecM o μ0 :=
  Equiv.Whole.FnF4Examples.entryMap_F4 _ _ inF4_vec corrP_vec o

set_option maxRecDepth 100000 in
/-- `@h0` is a `ScalarParamsCall` returning `<3 x i8>`: the vector return is in scope. -/
theorem scalarParamsCall_vec_h0 : ∃ fn, vecM.funcs[0]? = some fn ∧ ScalarParamsCall fn ∧
    Equiv.Bridge.TyRel v3i8 fn.ty.ret ∧ ∀ ι, ArgsRel ι argsV fn.ty.params argsL := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, vecM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.int 1, .int 116], .vec 3 (.int 8), false⟩ := by
    refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ScalarParamsCall; rw [hty]
  refine ⟨⟨?_, rfl⟩, .vec 3 _ _ (.int 8), fun ι => ⟨rfl, rfl, ?_⟩⟩
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact ⟨_, rfl⟩
  · intro j a t v ha ht hv
    match j, ha, ht, hv with
    | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 1, .int 1 _⟩
    | 1, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 116, .int 116 _⟩

/-! ## Both sides -/

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@h0(i1 true, i116 -1)` at `Orc.zero` returns `<i8 3, i8 0, i8 -1>`
(evaluated in the kernel). -/
theorem run_h0_vec_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} vecM 0 argsL FVM.Orc.zero = .ret evs (.ok (.ret lVec), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

section obsVec
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's call `@h0(i1 true, i116 -1)` returns `<i8 3, i8 0, i8 -1>`, with no output (by `vstep`). -/
theorem obs_h0_vec : ObsV (runVCall vecP v3i8 "h0" argsV) (.fin {} (.ret vVec)) := by
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [vecP] []))) = vecV from lower_vec,
    vecV, vagg, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]
end obsVec

/-- The two results are related at `<3 x i8>`, lane by lane. -/
theorem valRel_h0_vec (ι : PtrMap) : ValRel ι v3i8 vVec lVec := by
  apply Equiv.Bridge.valRel?_sound
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?]
  decide +kernel

/-- **The call results agree**: Vellvm's value and LLVM2Lean's `Orc.zero` value are related at
`<3 x i8>`, at every map. -/
theorem agree_h0_vec_zero :
    ObsV (runVCall vecP v3i8 "h0" argsV) (.fin {} (.ret vVec)) ∧
      (∃ evs st, LLVM2Lean.IR.runAt {} vecM 0 argsL FVM.Orc.zero = .ret evs (.ok (.ret lVec), st)) ∧
      ∀ ι, ValRel ι v3i8 vVec lVec :=
  ⟨obs_h0_vec, run_h0_vec_zero, valRel_h0_vec⟩

/-! ## Mutations (both sides defined) -/

/-- **Mutation (lane order)**: the reversed lanes are related to Vellvm's value at no map. -/
theorem not_valRel_h0_vec_rev (ι : PtrMap) : ¬ ValRel ι v3i8 vVec (.vec [lI8 255, lI8 0, lI8 3]) := by
  intro h
  have h' := Equiv.Bridge.valRel?_complete h
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- **Mutation (lane value)**: lane 1 changed from `0` to `1`. -/
theorem not_valRel_h0_vec_lane1 (ι : PtrMap) :
    ¬ ValRel ι v3i8 vVec (.vec [lI8 3, lI8 1, lI8 255]) := by
  intro h
  have h' := Equiv.Bridge.valRel?_complete h
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- **Mutation (shape)**: the same lanes as an aggregate are not related at the vector type. -/
theorem not_valRel_h0_vec_agg (ι : PtrMap) : ¬ ValRel ι v3i8 vVec (.agg [lI8 3, lI8 0, lI8 255]) := by
  intro h; cases h

/-! ## The vector instance through the headline

`runHyp_h0_vec`: `@h0`'s five instructions (`select`, `urem`, `shl`, `sub`, `trunc`) are quiet and not
calls, so every `Reach4Call` position satisfies the six run-hypothesis clauses (the `{i16}` instance's
`runHyp_h0_1` route). `agree_h0_vec` then applies `equiv_F4_call_agg` at `<3 x i8>`. -/

namespace H0VecRH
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

def h0Df : definition dtyp (cfg dtyp) := vecV.m_definitions[0]!
def h0B0 : block dtyp := (blks (df_instrs h0Df))[0]!
theorem fdefs : vecV.m_definitions = [h0Df, vecV.m_definitions[1]!] := rfl

theorem h0_unique (d : definition dtyp (cfg dtyp)) (hd : d ∈ (Equiv.Corr.lower vecP).m_definitions)
    (hn : dc_name (df_prototype d) = Name (string.ofString "h0")) : d = h0Df := by
  rw [lower_vec, fdefs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rfl
  · exact absurd hn (by decide +kernel)

/-- A quiet, non-call, non-library instruction that leaves the log alone. -/
def Q (i : Equiv.Whole.RunHypF3.VInstrT) : Prop :=
  Equiv.Whole.FnF4RunHypNoMem.quietI i = true ∧ isCall i = false ∧ libIntr? i = none ∧
    (∀ F s s' l l', logAfter F i s s' l l' → l' = l)

theorem h0Facts : RM.find (init (df_instrs h0Df)) (ocfg_map (blks (df_instrs h0Df))) = some h0B0 ∧
    ∃ i1 i2 i3 i4 i5, h0B0.blk_code = [i1, i2, i3, i4, i5] ∧ Q i1 ∧ Q i2 ∧ Q i3 ∧ Q i4 ∧ Q i5 ∧
    ∃ iid dt op mdT, h0B0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, _, _, _, _, _, rfl, ⟨rfl, rfl, rfl, fun _ _ _ _ _ h => h⟩, ⟨rfl, rfl, rfl, fun _ _ _ _ _ h => h⟩,
    ⟨rfl, rfl, rfl, fun _ _ _ _ _ h => h⟩, ⟨rfl, rfl, rfl, fun _ _ _ _ _ h => h⟩,
    ⟨rfl, rfl, rfl, fun _ _ _ _ _ h => h⟩, _, _, _, _, rfl⟩

/-- From a frame whose code is a list of `Q` instructions followed by a `ret` terminator and an empty
caller stack, every `VSteps4` position has a quiet, non-call head (or no head). -/
theorem steps_quiet {q : mcfg dtyp} {F : FTab} {iid : instr_id} {dt : dtyp} {op : exp dtyp}
    {mdT : List (metadata dtyp)} :
    ∀ (cd : code dtyp) (fr : VFrm) (s : FusedS) (log : N → Option LogE) (y : VPos),
      fr.code = cd → fr.term = ((iid, TERM_Ret (dt, op)), mdT) → (∀ i ∈ cd, Q i) →
      VSteps4 q F ⟨fr, [], s, log⟩ y →
      ∀ i c, y.top.code = i :: c → Equiv.Whole.FnF4RunHypNoMem.quietI i = true ∧ isCall i = false
  | [], fr, s, log, y, hc, ht, _, hs => by
    cases hs with
    | refl => intro i c h; have h' : fr.code = i :: c := h; rw [hc] at h'; cases h'
    | step h1 _ => exact absurd h1 (vstep4_ret_nil hc iid dt op mdT ht)
  | j :: cd, fr, s, log, y, hc, ht, hQ, hs => by
    have hj := hQ j (by simp)
    cases hs with
    | refl =>
      intro i c h; have h' : fr.code = i :: c := h; rw [hc] at h'; cases h'; exact ⟨hj.1, hj.2.1⟩
    | step h1 hs =>
      obtain ⟨s1, rfl, -⟩ := vstep4_drop hc hj.2.1 hj.2.2.1 (hj.2.2.2 F) h1
      exact steps_quiet cd { fr with code := cd } s1 log y rfl ht (fun i hi => hQ i (by simp [hi])) hs

/-- Every `Reach4Call` position of `@h0(i1 true, i116 -1)` has a quiet, non-call head (or no head). -/
theorem reach_facts (F : FTab) (x : VPos) (hx : Reach4Call vecP v3i8 "h0" argsV F x) :
    ∀ i c, x.top.code = i :: c → Equiv.Whole.FnF4RunHypNoMem.quietI i = true ∧ isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, -, -⟩ := hx
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb0, -, -, -, rfl⟩ := hE
  cases h0_unique df hdf hn
  obtain ⟨hfind, i1, i2, i3, i4, i5, hcode, q1, q2, q3, q4, q5, iid, dt, op, mdT, hterm⟩ := h0Facts
  rw [hfind] at hb0; cases hb0
  exact steps_quiet [i1, i2, i3, i4, i5] _ _ _ x hcode hterm
    (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption) hS
end H0VecRH

open H0VecRH in
/-- The run hypotheses hold for `@h0(i1 true, i116 -1)` (no memory instruction, no call). -/
theorem runHyp_h0_vec : RunHypF4Call vecP v3i8 "h0" argsV := by
  have k := fun F x (h : Reach4Call vecP v3i8 "h0" argsV F x) =>
    Equiv.Whole.FnF4RunHypNoMem.quiet_clauses (Equiv.Corr.lower vecP) F x
      (fun i c hc => (reach_facts F x h i c hc).1)
  refine ⟨fun F x h => (k F x h).1, fun F x h => (k F x h).2.1, fun F x h => (k F x h).2.2.1,
    fun F x h => ?_, fun F x h => (k F x h).2.2.2.1, fun F x h => (k F x h).2.2.2.2⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩
  have := (reach_facts F x h _ _ hc).2; simp [Equiv.Whole.RunHypF3.isCall] at this

/-- The arguments are related at every entry map. -/
theorem argsRelEntry_h0_vec : ∃ fn, vecM.funcs[0]? = some fn ∧
    ArgsRelEntry vecP vecM argsV fn.ty.params argsL := by
  obtain ⟨fn, h, -, -, hr⟩ := scalarParamsCall_vec_h0
  exact ⟨fn, h, fun _ μ0 _ _ => hr μ0.ι⟩

/-- **Instance through the headline, vector return**: LLVM2Lean's call `@h0(i1 true, i116 -1)` agrees
with Vellvm's `<i8 3, i8 0, i8 -1>` at every `LibOk` oracle (`equiv_F4_call_agg` at `<3 x i8>`). -/
theorem agree_h0_vec (o : FVM.Orc) (ho : LibOk vecM "" o) :
    ∃ μ0, EntryMap vecP vecM o μ0 ∧ Agree (CallRet μ0 v3i8) (.fin {} (.ret vVec))
      (ObsL (LLVM2Lean.IR.runAt {} vecM 0 argsL o)) := by
  obtain ⟨fn, hfn, hsc, hdt, -⟩ := scalarParamsCall_vec_h0
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_h0_vec
  rw [hfn] at hfn'; cases hfn'
  obtain ⟨g, hg, oV, hV, hL⟩ := equiv_F4_call_agg vecP vecM inF4_vec scalarParams_vec corrP_vec
    "h0" 0 fn fnIdx_vec_h0 hfn hsc v3i8 hdt argsV argsL hA runHyp_h0_vec
  rw [fnIdx_vec_h0] at hg; cases hg
  cases ObsV.unique hV obs_h0_vec
  exact hL o ho

end Equiv.Whole.FnF4AggVecExamples
