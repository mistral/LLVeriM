import Equiv.Whole.FnF4AggParamsProof
import Equiv.Whole.FnF4RunHypNoMem
import Equiv.Whole.FnF4Examples
import Equiv.Whole.ExamplesRunCommon

/-!
# Non-vacuity: `equiv_F4_call_aggp` with no open hypothesis

`FnF4AggParamsProof`'s rule-6 instance (F4ca-389, `e1ok_h1`/`mem_h1`) keeps `RunHypF4Call` as a
hypothesis, because its callee `@h1` calls an `alloca`/`store`/`load` callee. Here the program is
**quiet** (`FnF4RunHypNoMem.quietD`): `data/fn-call/fn_call_aggp_quiet.ll`, hand-written, recorded
with Vellvm's `vellvm -i` (Vellvm: `exit 0`, `i32 32822`). Its callee
`@h0([4 x i16] %a0) -> [4 x i16]` (index 0) is `extractvalue`, `add`, `insertvalue`, `insertvalue`,
`ret`, and `@main` calls it once as `@h0([4 x i16] [i16 2, i16 -32767, i16 3, i16 32051])`.

* **Outside tier (i)**: `@h0`'s parameter is `[4 x i16]`, so `scalarParamsD` fails
  (`not_scalarParams_quiet`); `aggParamsD` holds (`aggParams_quiet`).
* **`RunHypF4Call` discharged** (`runHyp_quiet_h0`): no definition has a memory instruction or a
  library/intrinsic call (`quietD_quiet`, kernel), so `FnF4RunHypNoMem.runHypF4Call_quiet` gives five
  clauses; the sixth, `BadPutsByte`, needs a `call` at the head, and every `Reach4Call` position of
  this call has a non-call head (`QRH.reach_facts`: `@h0`'s single block has four non-call
  instructions and a `ret`).
* **Instance** (`e1ok_quiet`, `mem_quiet`): `FnF4AggParamsProof.equiv_F4_call_aggp`/`_mem` applied with
  every premise discharged. The observation is Vellvm's `[2, -32767, 16, -32760]` (`obs_quiet`, by
  `vstep`), which LLVM2Lean's run at every `LibOk` oracle agrees with; at `Orc.zero` it returns the
  same lanes (`run_quiet_zero`, kernel).
* **Mutation, premises kept** (`not_mutated_quiet`): lane 3 of the observation changed
  (`-32760` → `-32759`); the program, callee, arguments and run hypotheses are unchanged, and the
  mutated conclusion is false (`not_conclusion_quiet_lane3`).
-/

namespace Equiv.Whole.FnF4AggParamsQuiet

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.FnF4AggParamsExamples (a4i16 vI16 vA lI16 lA argsV argsL argsRel_h1)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `fn_call_aggp_quiet.ll` (Vellvm). -/
def quietP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_aggp_quiet.ll.v.ast"
/-- `fn_call_aggp_quiet.ll` (LLVM2Lean). -/
def quietM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_aggp_quiet.ll"

/-! ## `fn_call_aggp_quiet.ll`, lowered -/

section lowerQuiet
set_option linter.unusedSimpArgs false
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4Examples (fnCall_tI fnCall_tP fnCall_tF)
/-- `fn_call_aggp_quiet.ll`, lowered (Vellvm). -/
def quietV : VProg := vellvm_prog% "data/fn-call/fn_call_aggp_quiet.ll.v.ast"
theorem quiet_tVoid (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lower_quiet : lower quietP = quietV := by
  have h1 : rid_lookup (Name (string% "h0")) (callee_attrs quietP) = some ([], [[]]) := rfl
  have h6 : rid_lookup (Name (string% "main")) (callee_attrs quietP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs quietP = C at h1 h6 ⊢
  simp only [rid_lookup, RM.find] at h1 h6
  simp [h1, h6, quietP, quietV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, rid_lookup,
    RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons, fnCall_tI, fnCall_tP, fnCall_tF, Equiv.Corr.typ_to_dtyp_Array,
    Equiv.Corr.typ_to_dtyp_Struct, Equiv.Corr.typ_to_dtyp_VecI, quiet_tVoid]
end lowerQuiet

/-! ## Premises -/

theorem inF4_quiet : Equiv.Fragment.InF4 quietP := by decide +kernel
/-- **Outside tier (i)**: `@h0`'s parameter is `[4 x i16]`. -/
theorem not_scalarParams_quiet : Equiv.Corr.scalarParamsD quietP = false := by decide +kernel
theorem aggParams_quiet : Equiv.Corr.aggParamsD quietP = true := by decide +kernel
theorem fnIdx_quiet_h0 : fnIdx quietM "h0" = some 0 := by decide +kernel
theorem corrP_quiet : Equiv.Corr.CorrP quietP quietM :=
  ⟨lower_quiet ▸ Equiv.Corr.corr?_sound' (by decide +kernel), Equiv.Corr.protoRel?_sound (by decide +kernel)⟩
/-- **Quiet**: no definition has a `load`, `store`, `alloca`, `getelementptr` or library call. -/
theorem quietD_quiet : Equiv.Whole.FnF4RunHypNoMem.quietD (Equiv.Corr.lower quietP) = true := by
  rw [lower_quiet]; decide +kernel

/-- `@h0` is an `ArgsCall` (but not a `ScalarParamsCall`) returning `[4 x i16]`. -/
theorem argsCall_quiet_h0 : ∃ fn, quietM.funcs[0]? = some fn ∧ ArgsCall fn ∧ ¬ ScalarParamsCall fn ∧
    Equiv.Bridge.TyRel a4i16 fn.ty.ret ∧ fn.ty.params = [.arr 4 (.int 16)] := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, quietM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.arr 4 (.int 16)], .arr 4 (.int 16), false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ArgsCall ScalarParamsCall; rw [hty]
  refine ⟨⟨?_, rfl⟩, ?_, .arr 4 _ _ (.int 16), rfl⟩
  · intro t ht; simp at ht; subst ht; rfl
  · rintro ⟨h, -⟩
    obtain ⟨w, hw⟩ := h _ List.mem_cons_self
    cases hw

/-- The call's arguments are related at every entry map. -/
theorem argsRelEntry_quiet_h0 : ∃ fn, quietM.funcs[0]? = some fn ∧
    ArgsRelEntry quietP quietM argsV fn.ty.params argsL := by
  obtain ⟨fn, h, -, -, -, hp⟩ := argsCall_quiet_h0
  exact ⟨fn, h, fun o μ0 _ _ => hp ▸ argsRel_h1 μ0.ι⟩

/-! ## `RunHypF4Call`, discharged -/

namespace QRH
open Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
open Equiv.Whole.FnF4Examples.SetpH (vstep4_drop vstep4_ret_nil)
set_option maxRecDepth 10000

def h0Df : definition dtyp (cfg dtyp) := quietV.m_definitions[0]!
def h0B0 : block dtyp := (blks (df_instrs h0Df))[0]!
theorem fdefs : quietV.m_definitions = [h0Df, quietV.m_definitions[1]!] := rfl

theorem h0_unique (d : definition dtyp (cfg dtyp)) (hd : d ∈ (Equiv.Corr.lower quietP).m_definitions)
    (hn : dc_name (df_prototype d) = Name (string.ofString "h0")) : d = h0Df := by
  rw [lower_quiet, fdefs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rfl
  · exact absurd hn (by decide +kernel)

/-- An instruction the steps below drop: not a call, not a library call, no log change. -/
def Drop (i : VInstrT) : Prop :=
  isCall i = false ∧ libIntr? i = none ∧ ∀ F s s' l l', logAfter F i s s' l l' → l' = l

theorem h0Facts : RM.find (init (df_instrs h0Df)) (ocfg_map (blks (df_instrs h0Df))) = some h0B0 ∧
    ∃ i1 i2 i3 i4, h0B0.blk_code = [i1, i2, i3, i4] ∧ Drop i1 ∧ Drop i2 ∧ Drop i3 ∧ Drop i4 ∧
    ∃ iid dt op mdT, h0B0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, _, _, _, _, rfl, ⟨rfl, rfl, fun _ _ _ _ _ h => h⟩, ⟨rfl, rfl, fun _ _ _ _ _ h => h⟩,
    ⟨rfl, rfl, fun _ _ _ _ _ h => h⟩, ⟨rfl, rfl, fun _ _ _ _ _ h => h⟩, _, _, _, _, rfl⟩

/-- Along `VSteps4` from a frame whose code is a list of `Drop` instructions ending in `ret`, on an
empty caller stack, every position's head (if any) is not a call. -/
theorem drops_noCall {q : mcfg dtyp} {F : FTab} {iid : instr_id} {dt : dtyp} {op : exp dtyp}
    {mdT : List (metadata dtyp)} :
    ∀ (code : code dtyp) (fr : VFrm) (s : FusedS) (log : N → Option LogE) (y : VPos),
      fr.code = code → (∀ i ∈ code, Drop i) → fr.term = ((iid, TERM_Ret (dt, op)), mdT) →
      VSteps4 q F ⟨fr, [], s, log⟩ y → ∀ i c, y.top.code = i :: c → isCall i = false
  | [], fr, s, log, y, hc, _, ht, hS => by
    cases hS with
    | refl => intro i c h; have h' : fr.code = i :: c := h; rw [hc] at h'; cases h'
    | step h1 _ => exact absurd h1 (vstep4_ret_nil hc iid dt op mdT ht)
  | j :: code, fr, s, log, y, hc, hD, ht, hS => by
    obtain ⟨hnc, hli, hla⟩ := hD j List.mem_cons_self
    cases hS with
    | refl =>
      intro i c h; have h' : fr.code = i :: c := h; rw [hc] at h'; cases h'; exact hnc
    | step h1 hs =>
      obtain ⟨s1, rfl, -⟩ := vstep4_drop hc hnc hli (hla F) h1
      exact drops_noCall code { fr with code := code } s1 log y rfl
        (fun i hi => hD i (List.mem_cons_of_mem _ hi)) ht hs

/-- Every `Reach4Call` position of `@h0(argsV)` has a non-call head (or no head). -/
theorem reach_facts (F : FTab) (x : VPos) (hx : Reach4Call quietP a4i16 "h0" argsV F x) :
    ∀ i c, x.top.code = i :: c → isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, -, -⟩ := hx
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb0, -, -, -, rfl⟩ := hE
  cases h0_unique df hdf hn
  obtain ⟨hfind, i1, i2, i3, i4, hcode, d1, d2, d3, d4, iid, dt, op, mdT, hterm⟩ := h0Facts
  rw [hfind] at hb0; cases hb0
  refine drops_noCall _ _ _ _ x hcode ?_ hterm hS
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> assumption
end QRH

open QRH in
/-- **The run hypotheses hold for `@h0(argsV)`**: the program is quiet (`quietD_quiet`), which gives
five clauses, and no reached position has a `call` at its head, which refutes `BadPutsByte`. -/
theorem runHyp_quiet_h0 : RunHypF4Call quietP a4i16 "h0" argsV := by
  refine Equiv.Whole.FnF4RunHypNoMem.runHypF4Call_quiet quietD_quiet a4i16 "h0" argsV ?_
  intro F x h
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩
  have := reach_facts F x h _ _ hc; simp [Equiv.Whole.RunHypF3.isCall] at this

/-! ## Both sides -/

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@h0([4 x i16] [2, -32767, 3, 32051])` at `Orc.zero` returns
`[2, -32767, 16, -32760]` (kernel). -/
theorem run_quiet_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} quietM 0 argsL FVM.Orc.zero =
      .ret evs (.ok (.ret (lA 2 (-32767) 16 (-32760))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

section obsQuiet
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000 in
set_option maxHeartbeats 32000000 in
/-- Vellvm's call `@h0([4 x i16] [2, -32767, 3, 32051])` returns `[2, -32767, 16, -32760]`, with no
output (by `vstep`). -/
theorem obs_quiet :
    ObsV (runVCall quietP a4i16 "h0" argsV) (.fin {} (.ret (vA 2 (-32767) 16 (-32760)))) := by
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [quietP] []))) = quietV from lower_quiet,
    quietV, vagg, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind, Std.TreeMap.maxKey?_eq_getLast?_keys]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]
end obsQuiet

/-- The two results are related at `[4 x i16]`, lane by lane. -/
theorem valRel_quiet (ι : PtrMap) :
    ValRel ι a4i16 (vA 2 (-32767) 16 (-32760)) (lA 2 (-32767) 16 (-32760)) := by
  apply Equiv.Bridge.valRel?_sound
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?]
  decide +kernel

/-! ## The theorem, every hypothesis discharged -/

/-- **Instance, no open hypothesis**: `equiv_F4_call_aggp` at `@h0([4 x i16] [2, -32767, 3, 32051])`
gives `E1okCall`. -/
theorem e1ok_quiet_call : E1okCall quietP quietM a4i16 "h0" argsV argsL := by
  obtain ⟨fn, hfn, hsc, -, hdt, -⟩ := argsCall_quiet_h0
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_quiet_h0
  rw [hfn] at hfn'; cases hfn'
  exact FnF4AggParamsProof.equiv_F4_call_aggp quietP quietM inF4_quiet aggParams_quiet corrP_quiet
    "h0" 0 fn fnIdx_quiet_h0 hfn hsc a4i16 hdt argsV argsL hA runHyp_quiet_h0

/-- **The conclusion at this call**: the observation is Vellvm's `[2, -32767, 16, -32760]`, which every
`LibOk` oracle's LLVM2Lean run agrees with. -/
theorem e1ok_quiet :
    ∀ o, LibOk quietM "" o → ∃ μ0, EntryMap quietP quietM o μ0 ∧
      Agree (CallRet μ0 a4i16) (.fin {} (.ret (vA 2 (-32767) 16 (-32760))))
        (ObsL (LLVM2Lean.IR.runAt {} quietM 0 argsL o)) := by
  obtain ⟨g, hg, oV, hV, h⟩ := e1ok_quiet_call
  rw [fnIdx_quiet_h0] at hg; cases hg
  rw [ObsV.unique hV obs_quiet] at h
  exact h

/-- **`equiv_F4_call_aggp_mem`, no open hypothesis**: when both calls of `@h0` return, the returned
values (and the final memories) are related by an extension of the entry map. -/
theorem mem_quiet (o : FVM.Orc) (ho : LibOk quietM "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall quietP a4i16 "h0" argsV) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} quietM 0 argsL o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap quietP quietM o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧
      ValRel μ.ι a4i16 v w := by
  obtain ⟨fn, hfn, hsc, -, hdt, -⟩ := argsCall_quiet_h0
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_quiet_h0
  rw [hfn] at hfn'; cases hfn'
  exact FnF4AggParamsProof.equiv_F4_call_aggp_mem quietP quietM inF4_quiet aggParams_quiet corrP_quiet
    "h0" 0 fn fnIdx_quiet_h0 hfn hsc a4i16 hdt argsV argsL hA runHyp_quiet_h0 o ho hV hL

/-- `mem_quiet` is not vacuous at `Orc.zero`: LLVM2Lean's call returns there (`run_quiet_zero`), so
`mem_quiet` relates its result to any Vellvm end value. -/
theorem mem_quiet_zero {sV : FusedS} {v : dvalue}
    (hV : VEndsAt (runVCall quietP a4i16 "h0" argsV) sV v) :
    ∃ l st, LLVM2Lean.IR.runAt {} quietM 0 argsL FVM.Orc.zero =
        .ret l (.ok (.ret (lA 2 (-32767) 16 (-32760))), st) ∧
      ∃ μ0, EntryMap quietP quietM FVM.Orc.zero μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧
        MemRel μ sV.1 st.mem ∧ ValRel μ.ι a4i16 v (lA 2 (-32767) 16 (-32760)) := by
  obtain ⟨l, st, hr⟩ := run_quiet_zero
  exact ⟨l, st, hr, mem_quiet FVM.Orc.zero (libOk_zero quietM "") hV hr⟩

/-! ## Mutation that keeps every premise true (rule 6)

The object mutated is the observation in the conclusion, lane 3 (`-32760` → `-32759`); the program,
the callee, the arguments and `runHyp_quiet_h0` are unchanged. -/

/-- `[2, -32767, 16, -32759]` (Vellvm side, mutated) is related to LLVM2Lean's real result under no
extension of any map. -/
theorem not_callRet_quiet_lane3 (μ0 : MemMap) :
    ¬ CallRet μ0 a4i16 (vA 2 (-32767) 16 (-32759)) (lA 2 (-32767) 16 (-32760)) := by
  rintro ⟨μ, -, h⟩
  have h' := Equiv.Bridge.valRel?_complete h
  simp only [Equiv.Bridge.valRel?, Equiv.Bridge.valRelElts?, Equiv.Bridge.baseRel?] at h'
  revert h'; decide +kernel

/-- The conclusion at this call with the observation mutated in lane 3 is false. -/
theorem not_conclusion_quiet_lane3 :
    ¬ ∀ o, LibOk quietM "" o → ∃ μ0, EntryMap quietP quietM o μ0 ∧
      Agree (CallRet μ0 a4i16) (.fin {} (.ret (vA 2 (-32767) 16 (-32759))))
        (ObsL (LLVM2Lean.IR.runAt {} quietM 0 argsL o)) := by
  intro h
  obtain ⟨μ0, -, hA⟩ := h FVM.Orc.zero (libOk_zero quietM "")
  obtain ⟨evs, st, hr⟩ := run_quiet_zero
  rw [hr] at hA
  simp only [ObsL] at hA
  split at hA
  · simp [Agree, End.Agree] at hA
  · simp only [Agree, End.Agree] at hA
    exact not_callRet_quiet_lane3 μ0 hA.2

/-- **Rule 6**: the theorem's conclusion at this call holds (every hypothesis discharged), and the same
conclusion with lane 3 mutated is false. -/
theorem not_mutated_quiet :
    (∀ o, LibOk quietM "" o → ∃ μ0, EntryMap quietP quietM o μ0 ∧
      Agree (CallRet μ0 a4i16) (.fin {} (.ret (vA 2 (-32767) 16 (-32760))))
        (ObsL (LLVM2Lean.IR.runAt {} quietM 0 argsL o))) ∧
    ¬ (∀ o, LibOk quietM "" o → ∃ μ0, EntryMap quietP quietM o μ0 ∧
      Agree (CallRet μ0 a4i16) (.fin {} (.ret (vA 2 (-32767) 16 (-32759))))
        (ObsL (LLVM2Lean.IR.runAt {} quietM 0 argsL o))) :=
  ⟨e1ok_quiet, not_conclusion_quiet_lane3⟩

end Equiv.Whole.FnF4AggParamsQuiet
