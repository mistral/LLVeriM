import Equiv.Whole.FnF4
import Equiv.Whole.ExamplesRunF1
import Equiv.Differences.MemKit
import Equiv.Whole.FnF4LEnt
import Equiv.Whole.ExamplesRunF1Recurse
import Equiv.Whole.FnF4RunHypNoMem
import Equiv.Whole.RunHypF3Pairs
import Equiv.Whole.RunHypF3Ctl
import Equiv.Whole.RunHypF3frExamples
import Equiv.Whole.BadLogGlobalsExamples

/-!
# Rule 6 for the per-call F4 statements: instance and mutations

**Status: proved** (no `sorry`; the recurse run-hypothesis instance is in
`FnF4ExamplesRecurse.lean`).

* **Instance**: `stage0/fidelity/recurse.ll`'s `@f` (`define i32 @f(i32 %n)`, which returns `n` by
  recursion), called with `i32 3`. Vellvm's call returns `i32 3` (`obs_recurse_f3`), and at every
  `LibOk` oracle LLVM2Lean's call `runAt {} recurseM 0 [i32 3]` agrees with it. The premises
  are discharged for this program: `recurseP` is in F4, `@f` is at index 0 and is scalar, and five
  of the six run-hypothesis clauses hold (`runHyp5_recurse_f3`). The sixth clause (`BadPutsByte`)
  and the two consequences `agree_recurse_f3` and `mem_recurse_f3` are in
  `FnF4ExamplesRecurse.lean` (`BadPutsByte` is discharged there by a
  direct reachability invariant). Rule 6's positive instance is carried by
  `fn_call.ll` (`runHyp_fnCall_set7`/`_get1`, `mem_fnCall_set7`).
* **Mutation 1** (the observation is pinned): Vellvm's call does not return `i32 4`
  (`not_obs_recurse_f3_4`).
* **Mutation 2** (the arguments are related): `i32 3` on Vellvm's side and `i32 4` on LLVM2Lean's
  side are not `ArgsRel`, so `equiv_F4_call` says nothing about that pair (`not_argsRel_3_4`).
* **Evaluated twin**: LLVM2Lean's own `runAt` on `@f(i32 3)` at `Orc.zero`
  returns `i32 3`, in the kernel, independent of `equiv_F4_call` (`run_recurse_f3_zero`, proved).
* **Entry maps exist**: `entryMap_recurse`, so `ArgsRelEntry` is not vacuous.
* **Final memory on `recurse.ll`**: the instance `mem_recurse_f3` is stated with
  `runHyp_recurse_f3` (see above); mutation `not_valRel_3_4` (proved: `i32 3` vs `i32 4` fails
  `ValRel` at every map).
* **Final memory**, on `data/fn-call/fn_call.ll`'s `@set(i32 7)`, which stores
  its argument to the global `@g`: both calls return and the conclusion of `equiv_F4_call_mem` holds
  (`mem_fnCall_set7`; LLVM2Lean's return is evaluated, `run_fnCall_set7_zero`, proved); with byte 0 of
  `@g` changed to 8 in LLVM2Lean's final memory, no extension of an entry map relates the memories
  (`not_mem_fnCall_set7_mut`); after `@setp(i32 INT_MAX)` (poison stored to `@g`), a `.bits 0 0`
  byte in its place is rejected too, because `EntryMap` pins the padding
  (`not_mem_fnCall_setp_pad`).
* **Run hypotheses scoped to the arguments**: `@get(i64 %i)` loads `@a[%i]`;
  `RunHypF4Call` holds for `i = 1` (`runHyp_fnCall_get1`) and fails for `i = 5`, a load past `@a`
  (`not_runHyp_fnCall_get5`).
-/

namespace Equiv.Whole.FnF4Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.ExamplesRunF1
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)
open Equiv.Whole.RelEntry (ArgsRel)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `i32`. -/
abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
/-- Vellvm's `i32 3`. -/
abbrev vI32_3 : dvalue := DVALUE_I 32 (Integers.repr 32 3)
/-- Vellvm's `i32 4`. -/
abbrev vI32_4 : dvalue := DVALUE_I 32 (Integers.repr 32 4)
/-- The call's Vellvm arguments, `(i32 3)`. -/
abbrev argsV3 : List (dtyp × dvalue) := [(i32, vI32_3)]
/-- The call's LLVM2Lean arguments, `(i32 3)`. -/
abbrev argsL3 : List LLVM2Lean.IR.Val := [.int 32 (.val 3#32)]


/-! ## Proof helpers -/

/-- An entry map exists for every F4 program corresponding to its module, at every oracle. -/
theorem entryMap_F4 (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (o : FVM.Orc) :
    ∃ μ0, EntryMap p m o μ0 := by
  have hD := Equiv.Corr.lower_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨sL, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_inF4 hp hc hD o
  obtain ⟨s0, hV⟩ := Equiv.Whole.FnF4VEnt.vPreCall_exists p m hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 p hp
  obtain ⟨μ0, h1, -, -, -, -, -, -, h8, h9, h10⟩ :=
    Equiv.Ops.MemInvInitF4.memInv_init_F4_call_pad hM hba hV
      (Equiv.Ops.MemInvInitF4.globalsLow_call hM hba hV hD) o sL hrun
  exact ⟨μ0, s0, sL, hV, hrun, h1, h8, h9, h10⟩

section obsRecurse
open ITree Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.RawIdMaps
open Vellvm.Syntax.ModuleRefs
open Equiv.Sim Equiv.Sim.VInstr Equiv Equiv.Corr
open Equiv.Whole.ExamplesRunF1Recurse (fDf rdefs f_proto bodyS call_f chk_of vi)

theorem vi3 : vi (BitVec.ofNat _ 3) = vI32_3 := by
  unfold vi Equiv.Bridge.Int.ofBV; congr 3

set_option maxRecDepth 10000 in
theorem obs_recurse_f3_aux : ObsV (runVCall recurseP i32 "f" argsV3) (.fin {} (.ret vI32_3)) := by
  have hp : Equiv.Fragment.InF4 recurseP := by decide +kernel
  have hd := Equiv.Corr.lower_F4 recurseP hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp corrP_recurse
  have hdf : fDf ∈ (Equiv.Corr.lower recurseP).m_definitions := by rw [lower_recurse, rdefs]; simp
  obtain ⟨F, fv, s0, h1, hfv, hchk, hfs, hls, hnull, htab, -⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_call_entry_F4_runs (link_all [recurseP] [])
      (Equiv.Corr.lower recurseP) fDf rfl
      (Equiv.Whole.BaFX.mcfg_ba_F4 recurseP hp) (Equiv.Whole.EntryF4.nodup_of_F4D hd)
      (Equiv.Whole.HniFX.hni_of_F4 recurseP hp) (by rw [lower_recurse]; simp [recurseV])
      (by rw [lower_recurse]; simp [recurseV])
      (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hdf i32 _ rfl argsV3
  obtain ⟨fvf, hlf, hdff⟩ := htab fDf hdf
  have hlf' : Maps.lookup (Name (string% "f")) (globals s0) = some fvf := hlf
  obtain ⟨han, hpa, hat⟩ := f_proto
  obtain ⟨s2, hb, ⟨fr, hfr⟩, hl2, -⟩ := bodyS F fvf 2 (by decide) s0 hlf'
    (fun s' h => call_f F fvf hdff (chk_of hnull hdff) 2 (by decide) s' h)
  have ha : argsV3 = [(i32, vi (BitVec.ofNat _ 3))] := by rw [vi3]
  have hc : CallSpec (mcfg_ctx F) (Call i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ 3))]) s0
      (.inr (vi (BitVec.ofNat _ 3))) (retSt s0 s2 fr) :=
    VRun_call F i32 CC_Ccc fv _ fDf s0 s2 _ fr hfv hchk (by rw [han]; rfl) (by rw [hpa])
      (by rw [hpa]; rfl) (by rw [hat]; rfl) rfl (fun K => hb K) hfr hl2
  have hn : fDf.df_prototype.dc_name = Name (string.ofString "f") := by decide +kernel
  rw [hn, ha] at h1
  unfold runVCall
  rw [ha, ← vi3, ObsV_TauTo h1]
  have he : interp_mcfg (denote_mcfg F i32 fv [(i32, vi (BitVec.ofNat _ 3))]) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ 3))])) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he, ObsV_TauTo (TauTo.bind_left (hc Ret) _), VRun_ret, bind_ret_l]
  simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret,
    ObsV_Ret, and_self]

end obsRecurse

/-- A finite observation that ends in `.ret v` gives Vellvm's call an end state (`VEndsAt`). -/
theorem vEndsAt_of_obsV {t : V.Tree} {o : Equiv.Out} {v : dvalue}
    (h : ObsV t (.fin o (.ret v))) : ∃ sV, VEndsAt t sV v := by
  generalize hx : (Obs.fin o (End.ret v) : Obs dvalue) = x at h
  induction h generalizing o with
  | done hn =>
    cases hx
    unfold V.node at hn
    split at hn <;> try cases hn
    rename_i s v' heq
    exact ⟨_, .ret heq⟩
  | step hn _ ih =>
    cases hx
    obtain ⟨sV, h⟩ := ih rfl
    exact ⟨sV, .step hn h⟩
  | div => cases hx

/-! ## Premises of `equiv_F4_call` for `recurse.ll`'s `@f` -/

theorem inF4_recurse : Equiv.Fragment.InF4 recurseP := by decide +kernel
theorem scalarParams_recurse : Equiv.Corr.scalarParamsD recurseP = true := by decide +kernel
theorem fnIdx_recurse_f : fnIdx recurseM "f" = some 0 := by decide +kernel
theorem scalarCall_recurse_f : ∃ fn, recurseM.funcs[0]? = some fn ∧ ScalarCall fn ∧
    Equiv.Bridge.TyRel i32 fn.ty.ret ∧ ∀ ι, ArgsRel ι argsV3 fn.ty.params argsL3 := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, recurseM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.int 32], .int 32, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ScalarCall; rw [hty]
  refine ⟨⟨?_, ⟨32, rfl⟩, rfl⟩, .int 32, fun ι => ⟨rfl, rfl, ?_⟩⟩
  · intro t ht; simp at ht; exact ⟨32, ht⟩
  · intro j a t v ha ht hv
    match j, ha, ht, hv with
    | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 32, .int 32 _⟩
/-- The arguments are related at every entry map (`ArgsRelEntry`, scalar: the map plays no role). -/
theorem argsRelEntry_recurse_f3 : ∃ fn, recurseM.funcs[0]? = some fn ∧
    ArgsRelEntry recurseP recurseM argsV3 fn.ty.params argsL3 := by
  obtain ⟨fn, h, -, -, hr⟩ := scalarCall_recurse_f
  exact ⟨fn, h, fun _ μ0 _ _ => hr μ0.ι⟩
/-- `recurse.ll` is quiet (`FnF4RunHypNoMem.quietD`: no memory instruction, no intrinsic call). -/
theorem quietD_recurse : Equiv.Whole.FnF4RunHypNoMem.quietD (Equiv.Corr.lower recurseP) = true := by
  rw [lower_recurse]; decide +kernel
/-- **Five of the six clauses** of `runHyp_recurse_f3` (in FnF4ExamplesRecurse; all but
`BadPutsByte`), from `FnF4RunHypNoMem.runHypF4Call_quiet5`. -/
theorem runHyp5_recurse_f3 :
    (∀ F x, Reach4Call recurseP i32 "f" argsV3 F x →
      ¬ Equiv.Whole.RunHypF3.Bad F (Equiv.Whole.GlueF4.withLogG (Equiv.Corr.lower recurseP) x)) ∧
    (∀ F x, Reach4Call recurseP i32 "f" argsV3 F x →
      ¬ Equiv.Whole.GlueF4.BadConstWrite (Equiv.Corr.lower recurseP) F x) ∧
    (∀ F x, Reach4Call recurseP i32 "f" argsV3 F x → ¬ Equiv.Whole.GlueF4.BadBoundMalloc F x) ∧
    (∀ F x, Reach4Call recurseP i32 "f" argsV3 F x →
      ¬ Equiv.Whole.GlueF4.BadIntrAccess (Equiv.Corr.lower recurseP) F x) ∧
    (∀ F x, Reach4Call recurseP i32 "f" argsV3 F x → ¬ Equiv.Whole.GlueF4.BadFree F x) :=
  Equiv.Whole.FnF4RunHypNoMem.runHypF4Call_quiet5 quietD_recurse i32 "f" argsV3

/-! ## Instance -/

/-- Vellvm's call `@f(i32 3)` returns `i32 3`, with no output. -/
theorem obs_recurse_f3 : ObsV (runVCall recurseP i32 "f" argsV3) (.fin {} (.ret vI32_3)) := by
  exact obs_recurse_f3_aux

/-! ## Mutations -/

/-- **Mutation 1**: Vellvm's call `@f(i32 3)` does not return `i32 4`. -/
theorem not_obs_recurse_f3_4 :
    ¬ ObsV (runVCall recurseP i32 "f" argsV3) (.fin {} (.ret vI32_4)) := by
  intro h
  have := ObsV.unique obs_recurse_f3 h
  injection this with _ h; injection h with h
  injection h with h; injection h with _ h
  have := congrArg (fun x => Integers.intval x) h
  revert this; decide +kernel

/-- **Mutation 2**: `i32 3` (Vellvm) and `i32 4` (LLVM2Lean) are not related arguments. -/
theorem not_argsRel_3_4 (ι : PtrMap) :
    ¬ ArgsRel ι argsV3 [.int 32] [.int 32 (.val 4#32)] := by
  rintro ⟨-, -, h⟩
  have h := (h 0 _ _ _ rfl rfl rfl).2
  cases h

/-! ## The instance on LLVM2Lean's real run

`agree_recurse_f3` (in FnF4ExamplesRecurse) is stated through `equiv_F4_call`'s conclusion.
Its evaluated twin below does not depend on the theorem it tests: LLVM2Lean's own `runAt` on
`@f(i32 3)` at `Orc.zero` (a `LibOk` oracle, `Whole.libOk_zero`) returns `i32 3`, evaluated in the
kernel. -/

set_option maxRecDepth 100000 in
theorem run_recurse_f3_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} recurseM 0 argsL3 FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 3#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-! ## Entry maps exist: `ArgsRelEntry` is not vacuous -/

/-- At every `LibOk` oracle there is an entry map for `recurse.ll`, so `ArgsRelEntry`'s
`∀ o μ0, LibOk → EntryMap → …` has instances. -/
theorem entryMap_recurse (o : FVM.Orc) (ho : LibOk recurseM "" o) :
    ∃ μ0, EntryMap recurseP recurseM o μ0 := by
  exact entryMap_F4 _ _ inF4_recurse corrP_recurse o

/-! ## Final memory on `recurse.ll` -/

/-- **Mutation** (the returned-value half of `equiv_F4_call_mem`): Vellvm's `i32 3` and an
LLVM2Lean `i32 4` are not `ValRel` at any map. -/
theorem not_valRel_3_4 (ι : PtrMap) : ¬ ValRel ι i32 vI32_3 (.int 32 (.val 4#32)) := by
  intro h
  cases h

/-! ## Rule 6 for `equiv_F4_call_mem`

`data/fn-call/fn_call.ll`: globals `@g = i32 0` (block 1) and `@a = [2 x i32] [10, 20]`;
`@set(i32 %x)` stores `%x` to `@g` and returns it, `@get(i64 %i)` loads `@a[%i]` (a gep without
`inbounds`), `@setp(i32 %x)` stores `add nsw %x, 1` to `@g` (poison at `INT_MAX`) and returns 0. -/

/-- `fn_call.ll` (Vellvm). -/
def fnCallP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call.ll.v.ast"
/-- `fn_call.ll` (LLVM2Lean). -/
def fnCallM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call.ll"

/-- `i64`. -/
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
/-- Vellvm's `(i32 7)`. -/
abbrev argsV7 : List (dtyp × dvalue) := [(i32, DVALUE_I 32 (Integers.repr 32 7))]
/-- LLVM2Lean's `(i32 7)`. -/
abbrev argsL7 : List LLVM2Lean.IR.Val := [.int 32 (.val 7#32)]
/-- Vellvm's `(i64 k)`. -/
abbrev argsVI (k : Z) : List (dtyp × dvalue) := [(i64, DVALUE_I 64 (Integers.repr 64 k))]


section lowerFnCall
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps

/-- `fn_call.ll`, lowered (Vellvm). -/
def fnCallV : VProg := vellvm_prog% "data/fn-call/fn_call.ll.v.ast"
theorem fnCall_tI (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem fnCall_tP (env) (t) : typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem fnCall_tF (env) (r ps va) : typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option maxRecDepth 10000 in
theorem lower_fnCall : lower fnCallP = fnCallV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "set")) (callee_attrs fnCallP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs fnCallP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs fnCallP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, fnCallP, fnCallV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons, fnCall_tI, fnCall_tP, fnCall_tF, Equiv.Corr.typ_to_dtyp_Array]
end lowerFnCall

theorem inF4_fnCall : Equiv.Fragment.InF4 fnCallP := by decide +kernel
theorem scalarParams_fnCall : Equiv.Corr.scalarParamsD fnCallP = true := by decide +kernel
theorem fnIdx_fnCall_set : fnIdx fnCallM "set" = some 0 := by decide +kernel
theorem fnIdx_fnCall_get : fnIdx fnCallM "get" = some 1 := by decide +kernel
theorem corrP_fnCall : Equiv.Corr.CorrP fnCallP fnCallM := by
  exact ⟨lower_fnCall ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
      Equiv.Corr.protoRel?_sound (by decide +kernel)⟩
/-- **Mutation** of `quietD`: `fn_call.ll` (a `store`, a `load`, a `getelementptr`) is not quiet, so
`runHypF4Call_quiet5` says nothing about its calls. -/
theorem not_quietD_fnCall : Equiv.Whole.FnF4RunHypNoMem.quietD (Equiv.Corr.lower fnCallP) = false := by
  rw [lower_fnCall]; decide +kernel
/-! ### `Get5`: `@get`'s facts and the gep of `@a` (used by `not_runHyp_fnCall_get5` and `FnCallRH`) -/

namespace Get5
open ITree Vellvm.Syntax.CFG Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4
set_option maxRecDepth 10000

def getDf : definition dtyp (cfg dtyp) := fnCallV.m_definitions[1]!
def getB0 : block dtyp := (blks (df_instrs getDf))[0]!
def gG : global dtyp := fnCallV.m_globals[0]!
def gA : global dtyp := fnCallV.m_globals[1]!
abbrev iId : raw_id := Name (string% "i")
abbrev qId : raw_id := Name (string% "q")
abbrev aGep : instr dtyp := INSTR_Op (OP_GetElementPtr gep_no_flags (DTYPE_Array false 2 i32)
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string% "a"))))
        [(i64, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))), (i64, EXP_Ident (ID_Local iId))])
abbrev aLd : instr dtyp := INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local qId)) [ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))]
theorem fdefs : ∃ d0 d2 d3, fnCallV.m_definitions = [d0, getDf, d2, d3] := ⟨_, _, _, rfl⟩
theorem fglobs : fnCallV.m_globals = [gG, gA] := rfl
theorem gG_id : gG.g_ident = Name (string% "g") ∧ gA.g_ident = Name (string% "a") ∧ gA.g_typ = DTYPE_Array false 2 i32 := ⟨rfl, rfl, rfl⟩
theorem getFacts : Vellvm.Syntax.RawIdMaps.RM.find (init (df_instrs getDf)) (ocfg_map (blks (df_instrs getDf))) = some getB0 ∧
    df_args getDf = [iId] ∧ ∃ md1 md2, getB0.blk_code = [((IId qId, aGep), md1), ((IId (Name (string% "x")), aLd), md2)] :=
  ⟨rfl, rfl, _, _, rfl⟩
abbrev v5 : dvalue := DVALUE_I 64 (Integers.repr 64 5)
abbrev v0 : dvalue := DVALUE_I 64 (Integers.repr 64 0)
theorem hv0 (l : Vellvm.Semantics.Handlers.local_env) (h : Maps.lookup iId l = some v5) : Equiv.Sim.AtomF3.atomValT3L l [(i64, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))), (i64, EXP_Ident (ID_Local iId))]
   = some [v0, v5] := by
  simp only [Equiv.Sim.AtomF3.atomValT3L, Equiv.Sim.AtomF3.atomValT3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, h]
  rfl
theorem hst : ∃ steps, Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Array false 2 i32) [v0, v5] = .raise_ret (some steps) ∧ Equiv.Ops.vsum steps = 20 :=
  ⟨_, rfl, by decide +kernel⟩
open Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps Equiv.Sim Equiv.Sim.VInstr Vellvm.Semantics.EOU in
theorem gepA_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (base : Z) (aid : N)
    (hg : Maps.lookup (Name (string% "a")) (globals s) = some (Equiv.Ops.vptr (base, some [aid])))
    (hi : Maps.lookup iId (locals s) = some v5) :
    ∃ a', a'.toInt = base.toInt + 20 ∧
      RunsTo F (denote_instr ((IId qId, aGep), md) va) s ()
        (withLocals s (Maps.add qId (Equiv.Ops.vptr (a', some [aid])) (locals s))) := by
  obtain ⟨steps, hs, hsum⟩ := hst
  have e := Equiv.Ops.eval_gep_steps gep_no_flags (DTYPE_Array false 2 i32) (base, some [aid]) [v0, v5] steps hs
  have hf : Vellvm.Semantics.Operations.Gep.gep_flags_violated gep_no_flags base steps = false := by
    simp [Vellvm.Semantics.Operations.Gep.gep_flags_violated, gep_no_flags, mk_gep_flags]
  have ht : Vellvm.Semantics.Operations.Gep.gep_trunc_violated gep_no_flags [v0, v5] = false := by
    simp [Vellvm.Semantics.Operations.Gep.gep_trunc_violated, gep_no_flags, mk_gep_flags]
  rw [hf, ht] at e
  refine ⟨base + Vellvm.Semantics.Operations.Gep.gep_offset steps, ?_, ?_⟩
  ·     rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt, hsum]
  intro T O r _ kk
  rw [denote_instr_op, bind_bind, Equiv.Sim.InstrF3.denote_exp'_gep, bind_bind, Equiv.Sim.Call.denote_exp'_global]
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ s _ hg).trans ?_
  simp only [ITree.bind_eq, bind_bind]
  refine (Equiv.Sim.AtomF3.VRun_atomT3L r _ _ s [v0, v5] (hv0 _ hi)).trans ?_
  simp only [Bool.false_or, Bool.or_false, Bool.false_eq_true, ite_false] at e
  rw [e, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

end Get5

/-! ### `FnCallRH`: `runHyp_fnCall_set7` and `runHyp_fnCall_get1`, every reached position by
inversion of `VSteps4` (the method of `RunHypF4frUninit`) -/

section FnCallRHs
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.ExamplesRunF1
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open ITree Vellvm.Syntax.CFG Vellvm.Semantics.InterpretationStack Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Get5
open Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps Equiv.Sim Equiv.Sim.VInstr Vellvm.Semantics.EOU
open Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
open Vellvm.Semantics.TopLevel

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
namespace FnCallRH
set_option maxRecDepth 10000

def setDf : definition dtyp (cfg dtyp) := fnCallV.m_definitions[0]!
def setB0 : block dtyp := (blks (df_instrs setDf))[0]!
def setpDf : definition dtyp (cfg dtyp) := fnCallV.m_definitions[2]!
def mainDf : definition dtyp (cfg dtyp) := fnCallV.m_definitions[3]!
theorem fdefs4 : fnCallV.m_definitions = [setDf, getDf, setpDf, mainDf] := rfl
abbrev xId : raw_id := Name (string% "x")
abbrev gId : raw_id := Name (string% "g")
abbrev al4 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
abbrev gSt : instr dtyp := INSTR_Store (i32, EXP_Ident (ID_Local xId))
  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global gId)) [al4]

theorem setFacts : RM.find (init (df_instrs setDf)) (ocfg_map (blks (df_instrs setDf))) = some setB0 ∧
    df_args setDf = [xId] ∧ ∃ i0 md iid dt op mdT, setB0.blk_code = [((IVoid i0, gSt), md)] ∧
    setB0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, rfl, _, _, _, _, _, _, rfl, rfl⟩

theorem getTerm : ∃ iid dt op mdT, getB0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨_, _, _, _, rfl⟩

theorem fc_set_entry {F : FTab} {fv : dvalue} {s0 : FusedS} {x0 : VPos}
    (hE : VFnEntry (Equiv.Corr.lower fnCallP) F "set" fv argsV7 s0 x0) :
    ∃ va σ2, x0 = ⟨entryFrm setDf setB0 (some va), [],
      callStV s0 σ2 [(xId, (i32, DVALUE_I 32 (Integers.repr 32 7)))], fun _ => none⟩ := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb, hcomb, -, -, rfl⟩ := hE
  rw [lower_fnCall, fdefs4] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl | rfl | rfl
  · obtain ⟨hfind, hargs, -⟩ := setFacts
    rw [hfind] at hb; cases hb
    rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by rw [hargs]; rfl)] at hcomb
    cases hcomb
    rw [hargs]
    exact ⟨va, σ2, rfl⟩
  all_goals exact absurd hn (by decide +kernel)

theorem fc_globals {s0 : FusedS} (hV : VPreCall (Equiv.Corr.lower fnCallP) s0) :
    ∃ bG aG bA aA, Maps.lookup gG.g_ident s0.2.2 = some (Equiv.Ops.vptr (bG, some [aG])) ∧
      Maps.lookup gA.g_ident s0.2.2 = some (Equiv.Ops.vptr (bA, some [aA])) ∧ aG ≠ aA ∧
      0 < bG.toInt ∧ bG.toInt < 2 ^ 63 ∧ 0 < bA.toInt ∧ bA.toInt < 2 ^ 63 := by
  have hD := Equiv.Corr.lower_F4 fnCallP inF4_fnCall
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_fnCall corrP_fnCall
  obtain ⟨sL, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_inF4 inF4_fnCall corrP_fnCall hD FVM.Orc.zero
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 fnCallP inF4_fnCall
  obtain ⟨μ0, -, -, -, -, hVA, -, -, -, hBlk, -⟩ :=
    Equiv.Ops.MemInvInitF4.memInv_init_F4_call_pad hM hba hV
      (Equiv.Ops.MemInvInitF4.globalsLow_call hM hba hV hD) FVM.Orc.zero sL hrun
  obtain ⟨aG, bG, kG, -, hgG, hbG, -, -, hkG, -⟩ := hBlk 0 gG (by rw [lower_fnCall, fglobs]; rfl)
  obtain ⟨aA, bA, kA, -, hgA, hbA, -, -, hkA, -⟩ := hBlk 1 gA (by rw [lower_fnCall, fglobs]; rfl)
  have hne : aG ≠ aA := by rintro rfl; rw [hbG] at hbA; cases hbA
  obtain ⟨p1, p2⟩ := hVA.base _ _ _ _ hbG hkG
  obtain ⟨q1, q2⟩ := hVA.base _ _ _ _ hbA hkA
  exact ⟨bG, aG, bA, aA, hgG, hgA, hne, p1, by omega, q1, by omega⟩

/-! ## F4's machine from a non-call head (the `RunHypF4frUninit` method, over `VStep4`) -/

theorem vstep4_code {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · obtain ⟨s', log', rfl, -⟩ := vstep_instr_inv hc hnc hv
    exact ⟨s', log', rfl⟩
  · cases hl with
    | intr _ _ _ _ _ s' _ log' _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨s', log', rfl⟩
    | io _ _ _ _ _ _ s' _ _ _ _ _ _ _ _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨s', _, rfl⟩

theorem vstep4_ret_nil {q : mcfg dtyp} {F : FTab} {fr : VFrm} {s : FusedS} {log : N → Option LogE}
    {y : VPos} (hc : fr.code = []) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret (dt, op)), md)) : ¬ VStep4 q F ⟨fr, [], s, log⟩ y := by
  rintro ⟨⟨h, -⟩ | ⟨hl, -⟩, -⟩
  · exact vstep_ret_nil hc iid dt op md ht h
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-- No global of `fn_call.ll` is `constant`, so no store is `BadConstWrite`. -/
theorem not_constWrite (F : FTab) (x : VPos) : ¬ BadConstWrite (Equiv.Corr.lower fnCallP) F x := by
  rintro ⟨_, _, _, _, _, _, _, _, g, -, -, -, hg, hc, -⟩
  rw [lower_fnCall, fglobs] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> revert hc <;> decide +kernel

/-- Clauses 3–6 at a position without a `call` at its head. -/
theorem rest_noCall {q : mcfg dtyp} {F : FTab} {x : VPos}
    (hnc : ∀ i c, x.top.code = i :: c → isCall i = false) :
    ¬ BadBoundMalloc F x ∧ ¬ BadPutsByte F x ∧ ¬ BadIntrAccess q F x ∧ ¬ BadFree F x := by
  have hM : headMalloc x = none := by
    unfold headMalloc; split
    · rename_i h; have := hnc _ _ h; simp [isCall] at this
    · rfl
  have hF : headFree x = none := by
    unfold headFree; split
    · rename_i h; have := hnc _ _ h; simp [isCall] at this
    · rfl
  have hI : headMemIntr x = none := by
    unfold headMemIntr; split
    · rename_i h; have := hnc _ _ h; simp [isCall] at this
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, h, -⟩; rw [hM] at h; cases h
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩
    have := hnc _ _ h; simp [isCall] at this
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩; rw [hI] at h; cases h
  · rintro ⟨_, _, _, _, h, -⟩; rw [hF] at h; cases h

/-- **A load or store** whose pointer operand evaluates to `(a, [aid])`, in range and aligned
against its logged allocation, is not `Bad`. -/
theorem access_bad_okE {F : FTab} {x : VPos} {t du : dtyp} {k : N} {e : exp dtyp} (a : Z) (aid : N) (le : LogE)
    (hA : headAccess x = some (t, k, du, e))
    (hev : EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : x.log aid = some le) (h0 : 0 ≤ a.toInt)
    (hhi : a.toInt + ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat : Int) ≤ 2 ^ 64)
    (hin : inAlloc (a.toInt - le.base.toInt) (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      le.size.toNat = true)
    (hal : k.toNat ∣ le.align.toNat ∧ (k.toNat : Int) ∣ a.toInt - le.base.toInt) : ¬ Bad F x := by
  rintro ((⟨t', k', du', e', v, a', aid', hh, he, hp, hn⟩ | ⟨t', k', du', e', v, a', aid', le', hh, he, hp, hle, hn⟩) | hb | ⟨t', k', du', e', v, a', aid', le', hh, he, hp, hle, hn⟩ | hb)
  · rw [hA] at hh; cases hh; cases EvalTo.det hev he; cases hp; exact hn ⟨h0, hhi⟩
  · rw [hA] at hh; cases hh; cases EvalTo.det hev he; cases hp
    rw [hlog] at hle; cases hle; rw [hin] at hn; cases hn
  · obtain ⟨id, fl, t', du', e', idxs, md, c', h'⟩ := badInbounds_head hb
    unfold headAccess at hA; rw [h'] at hA; cases hA
  · rw [hA] at hh; cases hh; cases EvalTo.det hev he; cases hp
    rw [hlog] at hle; cases hle; exact hn hal
  · obtain ⟨id, t', anns, md, c', n, h', -⟩ := hb
    unfold headAccess at hA; rw [h'] at hA; cases hA


/-! ## `@set(i32 7)` -/

/-- **Every `Reach4Call` position of `@set(i32 7)`** is not `Bad` over `logG` and has no `call` at
its head: the entry, at `store i32 %x, ptr @g, align 4` (4 bytes at offset 0 of `@g`'s logged
`i32`, declared alignment 4), and the `ret`, after which there is no step. -/
theorem set7_facts (F : FTab) (x : VPos) (hx : Reach4Call fnCallP i32 "set" argsV7 F x) :
    ¬ Bad F (withLogG (Equiv.Corr.lower fnCallP) x) ∧ ∀ i c, x.top.code = i :: c → isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, hV, rfl⟩ := hx
  obtain ⟨va, σ2, rfl⟩ := fc_set_entry hE
  obtain ⟨bG, aG, bA, aA, hgG, hgA, hne, hG0, hG1, -, -⟩ := fc_globals hV
  obtain ⟨-, -, i0, md, iid, dt, op, mdT, hcode, hterm⟩ := setFacts
  have hc0 : (entryFrm setDf setB0 (some va)).code = ((IVoid i0, gSt), md) :: [] := hcode
  cases hS with
  | refl =>
    refine ⟨fun hb => ?_, fun i c h => by rw [hc0] at h; cases h; rfl⟩
    let x0 : VPos := ⟨entryFrm setDf setB0 (some va), [],
      callStV s0 σ2 [(xId, (i32, DVALUE_I 32 (Integers.repr 32 7)))], fun _ => none⟩
    have hgG' : Maps.lookup gG.g_ident (globals x0.st) = some (Equiv.Ops.vptr (bG, some [aG])) := hgG
    have hgA' : Maps.lookup gA.g_ident (globals x0.st) = some (Equiv.Ops.vptr (bA, some [aA])) := hgA
    have hlog : (withLogG (Equiv.Corr.lower fnCallP) x0).log aG =
        some ⟨bG, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp gG.g_typ, declAlign gG.g_typ []⟩ := by
      simp only [withLogG, logG, globalLogE, lower_fnCall, fglobs, List.findSome?_cons, hgG', hgA']
      simp [ptrOf, Equiv.Bridge.VPtr.aid?]; rfl
    refine access_bad_okE (x := withLogG (Equiv.Corr.lower fnCallP) x0) bG aG _
      (show headAccess (withLogG (Equiv.Corr.lower fnCallP) x0) = _ by
        show headAccess ⟨_, _, _, _⟩ = _; unfold headAccess; rw [hc0])
      (BadLogGlobalsExamples.evalTo_global (gG_id.1 ▸ hgG')) hlog (by omega) ?_ ?_ ?_ hb
    · have : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
      rw [this]; push_cast; omega
    · have h1 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
      have h2 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp gG.g_typ).toNat = 4 := by decide +kernel
      rw [h1, h2]; simp [inAlloc]
    · have h1 : (accAlign i32 [al4]).toNat = 4 := by decide +kernel
      have h2 : (declAlign gG.g_typ []).toNat = 4 := by decide +kernel
      rw [h1, h2]; simp
  | step h1 hs =>
  obtain ⟨s1, log1, rfl⟩ := vstep4_code hc0 rfl h1
  cases hs with
  | refl =>
    exact ⟨Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem (fun i c h => by cases h), fun i c h => by cases h⟩
  | step h2 _ => exact absurd h2 (vstep4_ret_nil rfl iid dt op mdT hterm)

/-- The run hypotheses hold for `@set(i32 7)`. -/
theorem runHyp_fnCall_set7' : RunHypF4Call fnCallP i32 "set" argsV7 := by
  refine ⟨fun F x hx => (set7_facts F x hx).1, fun F x _ => not_constWrite F x,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (set7_facts F x hx).2).1,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (set7_facts F x hx).2).2.1,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (set7_facts F x hx).2).2.2.1,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (set7_facts F x hx).2).2.2.2⟩


/-! ## `@get(i64 1)` -/

theorem vstep4_inv_ret {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false)
    (hret : ∃ s1, TauTo (VRun (mcfg_ctx F) (denote_instr i fr.va) s) (Ret (s1, ())))
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ ∧ RunsTo F (denote_instr i fr.va) s () s' ∧
      logAfter F i s s' log log' := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · exact vstep_instr_inv hc hnc hv
  · cases hl with
    | intr _ i' c' _ _ _ _ _ _ hc' hn =>
      rw [hc] at hc'; cases hc'
      exfalso; unfold isCall at hnc; unfold GlueF4.libIntr? at hn
      split at hn
      · rename_i h; rw [h] at hnc; cases hnc
      · cases hn
    | io _ i' c' _ _ s1 _ _ dt cc fv args kV ld bs hc' hr =>
      rw [hc] at hc'; cases hc'
      obtain ⟨s2, h2⟩ := hret
      obtain ⟨h1, k', h3, -⟩ := hr (VRunner (mcfg_ctx F) Unit) rfl
        (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
      have hv := h1.trans h3
      simp only [bind_ret_r, VRunner] at hv
      exact (Equiv.Whole.GlueExamples.TauTo_ret_vis h2 hv).elim

abbrev v1 : dvalue := DVALUE_I 64 (Integers.repr 64 1)
abbrev ldX : instr_id := IId (Name (string% "x"))

theorem fc_get_entry {F : FTab} {fv : dvalue} {s0 : FusedS} {x0 : VPos}
    (hE : VFnEntry (Equiv.Corr.lower fnCallP) F "get" fv (argsVI 1) s0 x0) :
    ∃ va σ2, x0 = ⟨entryFrm getDf getB0 (some va), [], callStV s0 σ2 [(iId, (i64, v1))], fun _ => none⟩ := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb, hcomb, -, -, rfl⟩ := hE
  rw [lower_fnCall, fdefs4] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl | rfl | rfl
  · exact absurd hn (by decide +kernel)
  · obtain ⟨hfind, hargs, -⟩ := getFacts
    rw [hfind] at hb; cases hb
    rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by rw [hargs]; rfl)] at hcomb
    cases hcomb
    rw [hargs]
    exact ⟨va, σ2, rfl⟩
  all_goals exact absurd hn (by decide +kernel)

theorem hv1 (l : Vellvm.Semantics.Handlers.local_env) (h : Maps.lookup iId l = some v1) : Equiv.Sim.AtomF3.atomValT3L l [(i64, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))), (i64, EXP_Ident (ID_Local iId))]
   = some [v0, v1] := by
  simp only [Equiv.Sim.AtomF3.atomValT3L, Equiv.Sim.AtomF3.atomValT3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, h]
  rfl
theorem hst1 : ∃ steps, Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Array false 2 i32) [v0, v1] = .raise_ret (some steps) ∧ Equiv.Ops.vsum steps = 4 :=
  ⟨_, rfl, by decide +kernel⟩
theorem gepA_step1 (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (base : Z) (aid : N)
    (hg : Maps.lookup (Name (string% "a")) (globals s) = some (Equiv.Ops.vptr (base, some [aid])))
    (hi : Maps.lookup iId (locals s) = some v1) :
    ∃ a', a'.toInt = base.toInt + 4 ∧
      RunsTo F (denote_instr ((IId qId, aGep), md) va) s ()
        (withLocals s (Maps.add qId (Equiv.Ops.vptr (a', some [aid])) (locals s))) := by
  obtain ⟨steps, hs, hsum⟩ := hst1
  have e := Equiv.Ops.eval_gep_steps gep_no_flags (DTYPE_Array false 2 i32) (base, some [aid]) [v0, v1] steps hs
  have hf : Vellvm.Semantics.Operations.Gep.gep_flags_violated gep_no_flags base steps = false := by
    simp [Vellvm.Semantics.Operations.Gep.gep_flags_violated, gep_no_flags]
  have ht : Vellvm.Semantics.Operations.Gep.gep_trunc_violated gep_no_flags [v0, v1] = false := by
    simp [Vellvm.Semantics.Operations.Gep.gep_trunc_violated, gep_no_flags]
  rw [hf, ht] at e
  refine ⟨base + Vellvm.Semantics.Operations.Gep.gep_offset steps, ?_, ?_⟩
  · rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt, hsum]
  intro T O r _ kk
  rw [denote_instr_op, bind_bind, Equiv.Sim.InstrF3.denote_exp'_gep, bind_bind, Equiv.Sim.Call.denote_exp'_global]
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ s _ hg).trans ?_
  simp only [bind_bind]
  refine (Equiv.Sim.AtomF3.VRun_atomT3L r _ _ s [v0, v1] (hv1 _ hi)).trans ?_
  simp only [Bool.or_false, Bool.false_eq_true, ite_false] at e
  rw [e, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-- At a flagless `gep` head nothing is `Bad`. -/
theorem gep_not_bad {F : FTab} {x : VPos} {id : raw_id} {t du : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr gep_no_flags t (du, e) idxs)), md) :: c) :
    ¬ Bad F x := by
  have hA : headAccess x = none := by unfold headAccess; rw [h]
  rintro (hb | hb | hb | hb)
  · exact not_badAccess_of_none hA hb
  · rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h', hfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h', hfl, -⟩ <;> rw [h] at h' <;> cases h' <;>
      revert hfl <;> decide
  · exact not_badAlign_of_none hA hb
  · exact not_badBound_of_head h (by intros; simp) hb

/-- **Every `Reach4Call` position of `@get(i64 1)`** is not `Bad` over `logG` and has no `call` at
its head: the entry, at the flagless `gep` of `@a` by `%i = 1`; then the `load i32, ptr %q, align 4`
at `@a + 4` (4 bytes at offset 4 of `@a`'s logged 8-byte `[2 x i32]`, declared alignment 4); then the
`ret`, after which there is no step. -/
theorem get1_facts (F : FTab) (x : VPos) (hx : Reach4Call fnCallP i32 "get" (argsVI 1) F x) :
    ¬ Bad F (withLogG (Equiv.Corr.lower fnCallP) x) ∧ ∀ i c, x.top.code = i :: c → isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, hV, rfl⟩ := hx
  obtain ⟨va, σ2, rfl⟩ := fc_get_entry hE
  obtain ⟨bG, aG, bA, aA, hgG, hgA, hne, -, -, hA0, hA1⟩ := fc_globals hV
  obtain ⟨-, -, md1, md2, hcode⟩ := getFacts
  obtain ⟨iid, dt, op, mdT, hterm⟩ := getTerm
  have hc0 : (entryFrm getDf getB0 (some va)).code =
      ((IId qId, aGep), md1) :: [((ldX, aLd), md2)] := hcode
  let st0 := callStV s0 σ2 [(iId, (i64, v1))]
  cases hS with
  | refl =>
    exact ⟨gep_not_bad (x := withLogG _ ⟨_, _, _, _⟩) hc0, fun i c h => by rw [hc0] at h; cases h; rfl⟩
  | step h1 hs =>
  have hi : Maps.lookup iId (locals st0) = some v1 := by
    show Maps.lookup iId (Maps.add iId v1 Maps.empty) = some v1
    exact RMLaw.lookup_add_eq _ _ _
  have hga : Maps.lookup (Name (string% "a")) (globals st0) = some (Equiv.Ops.vptr (bA, some [aA])) := hgA
  obtain ⟨a1, ha1, hrun⟩ := gepA_step1 F md1 (some va) st0 bA aA hga hi
  obtain ⟨s1, log1, rfl, hr1, hl1⟩ := vstep4_inv_ret hc0 rfl ⟨_, RunsTo.vrun hrun⟩ h1
  cases (RunsTo.det hr1 hrun).2
  have hl1' : log1 = fun _ => none := hl1
  subst hl1'
  cases hs with
  | refl =>
    refine ⟨fun hb => ?_, fun i c h => by cases h; rfl⟩
    let x1 : VPos := ⟨{ entryFrm getDf getB0 (some va) with code := [((ldX, aLd), md2)] }, [],
      withLocals st0 (Maps.add qId (Equiv.Ops.vptr (a1, some [aA])) (locals st0)), fun _ => none⟩
    have hgG' : Maps.lookup gG.g_ident (globals x1.st) = some (Equiv.Ops.vptr (bG, some [aG])) := hgG
    have hgA' : Maps.lookup gA.g_ident (globals x1.st) = some (Equiv.Ops.vptr (bA, some [aA])) := hgA
    have hlog : (withLogG (Equiv.Corr.lower fnCallP) x1).log aA =
        some ⟨bA, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp gA.g_typ, declAlign gA.g_typ []⟩ := by
      simp only [withLogG, logG, globalLogE, lower_fnCall, fglobs, List.findSome?_cons, hgG', hgA']
      simp [ptrOf, Equiv.Bridge.VPtr.aid?, hne]; rfl
    refine access_bad_okE (x := withLogG (Equiv.Corr.lower fnCallP) x1) a1 aA _ rfl
      (fun r _ k => VRun_atom r _ _ k _ _ (RMLaw.lookup_add_eq _ _ _)) hlog (by omega) ?_ ?_ ?_ hb
    · have : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
      rw [this]; push_cast; omega
    · have h1 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
      have h2 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp gA.g_typ).toNat = 8 := by decide +kernel
      rw [h1, h2, ha1]; simp [inAlloc]; omega
    · have h1 : (accAlign i32 [ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))]).toNat = 4 := by
        decide +kernel
      have h2 : (declAlign gA.g_typ []).toNat = 4 := by decide +kernel
      rw [h1, h2, ha1]; exact ⟨Nat.dvd_refl _, ⟨1, by show bA.toInt + 4 - bA.toInt = _; omega⟩⟩
  | step h2 hs =>
  obtain ⟨s2, log2, rfl⟩ := vstep4_code rfl rfl h2
  cases hs with
  | refl =>
    exact ⟨Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem (fun i c h => by cases h), fun i c h => by cases h⟩
  | step h3 _ => exact absurd h3 (vstep4_ret_nil rfl iid dt op mdT hterm)

/-- The run hypotheses hold for `@get(i64 1)`. -/
theorem runHyp_fnCall_get1' : RunHypF4Call fnCallP i32 "get" (argsVI 1) := by
  refine ⟨fun F x hx => (get1_facts F x hx).1, fun F x _ => not_constWrite F x,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (get1_facts F x hx).2).1,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (get1_facts F x hx).2).2.1,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (get1_facts F x hx).2).2.2.1,
    fun F x hx => (rest_noCall (q := Equiv.Corr.lower fnCallP) (get1_facts F x hx).2).2.2.2⟩

end FnCallRH
end FnCallRHs

/-- The run hypotheses hold for `@set(i32 7)`. -/
theorem runHyp_fnCall_set7 : RunHypF4Call fnCallP i32 "set" argsV7 :=
  FnCallRH.runHyp_fnCall_set7'

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@set(i32 7)` at `Orc.zero` returns `i32 7` (evaluated in the kernel). -/
theorem run_fnCall_set7_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} fnCallM 0 argsL7 FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 7#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-! ### Helpers of the memory mutations (`MutT`) -/

namespace MutT
open LLVM2Lean FVM Equiv.Bridge Equiv.Whole.FnF4
open Vellvm.Syntax.DynamicTypes

def stOf : IR.Exec.Halt IR.Event IR.MCfg IR.MEnd × Unit → Option IR.St
  | (.done _ (.ok (.ret _), s), _) => some s
  | _ => none

theorem st_of_run {m : IR.Module} {f : IR.FnId} {args : List IR.Val} {fuel : Nat} {P : IR.St → Bool}
    (h : (stOf (IR.Exec.run {} m (IR.Exec.callSetup m f args) Orc.zero (fun _ _ _ => ()) fuel ())).any P = true)
    {l : List IR.Event} {w : IR.Val} {st : IR.St}
    (hL : IR.runAt {} m f args Orc.zero = .ret l (.ok (.ret w), st)) : P st = true := by
  generalize hr : IR.Exec.run {} m (IR.Exec.callSetup m f args) Orc.zero (fun _ _ _ => ()) fuel () = r at h
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret v =>
        have := IR.Exec.runAt_of_done {} m f args Orc.zero _ fuel () () out _ hr
        rw [hL] at this
        simp only [IR.Exec.finish] at this
        injection this with _ h2
        cases h2
        simpa [stOf] using h
      | _ => simp [stOf] at h
    | error _ => simp [stOf] at h
  | _ => simp [stOf] at h

theorem byteRel_bits_det {ι ι' : PtrMap} {mb : Vellvm.Semantics.MemoryBytes.memory_byte} {v v' : BitVec 8}
    (h : ByteRel ι mb (.bits v 0)) (h' : ByteRel ι' mb (.bits v' 0)) : v = v' := by
  cases h with
  | int x => cases h'; rfl
  | noprov p a res sole i hi hp =>
    cases h' with
    | noprov _ a' _ _ _ _ hp' => cases hp <;> cases hp' <;> rfl
  | mixed bits _ _ hl hb =>
    cases h' with
    | mixed _ _ _ _ hb' =>
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have e1 := hb j (by omega); have e2 := hb' j (by omega)
      revert e1 e2
      cases bits[j] <;> simp [BitRel]
      intro a b; rw [a, b]

theorem byteRel_poison_zero {ι ι' : PtrMap} {mb : Vellvm.Semantics.MemoryBytes.memory_byte} {v pm : BitVec 8}
    (h : ByteRel ι mb (.bits v pm)) (hpm : pm ≠ 0) : ¬ ByteRel ι' mb (.bits 0 0) := by
  intro h'
  cases h with
  | int x => exact hpm rfl
  | noprov p a res sole i hi hp => exact hpm rfl
  | mixed bits _ _ hl hb =>
    cases h' with
    | mixed _ _ _ _ hb' =>
      apply hpm
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have e1 := hb j (by omega); have e2 := hb' j (by omega)
      revert e1 e2
      cases bits[j] <;> simp [BitRel] <;> intro a _ _ <;> exact a

end MutT

namespace MutT
open LLVM2Lean FVM Equiv.Bridge Equiv.Whole.FnF4
open Vellvm.Syntax.DynamicTypes

/-- The byte at `@g` (block 1, offset 0) under two `MemRel`s at maps extending entry maps:
both read Vellvm's same byte `mb`, and the `CellRel`s at the two LLVM2Lean bytes. -/
theorem g_cells {sV : Vellvm.Semantics.InterpretationStack.FusedS} {m1 m2 : IR.Mem} {k : IR.BlockMeta}
    {μ01 μ02 μ1 μ2 : MemMap}
    (hE1 : EntryMap fnCallP fnCallM Orc.zero μ01) (hE2 : EntryMap fnCallP fnCallM Orc.zero μ02)
    (hle1 : MemMap.Le μ01 μ1) (hle2 : MemMap.Le μ02 μ2)
    (hR1 : MemRel μ1 sV.1 m1) (hR2 : MemRel μ2 sV.1 m2)
    (hk1 : m1.meta? 1 = some k) (hk2 : m2.meta? 1 = some k) (hal : k.live = .alive) (hsz : 0 < k.size) :
    ∃ mb, CellRel μ1 1 k 0 mb (m1.byteAt 1 0) ∧ CellRel μ2 1 k 0 mb (m2.byteAt 1 0) := by
  obtain ⟨s1, sL1, hV1, -, -, -, hB1, -⟩ := hE1
  obtain ⟨s2, sL2, hV2, -, -, -, hB2, -⟩ := hE2
  cases vPreCall_det hV1 hV2
  obtain ⟨g, hg, hgt⟩ : ∃ g, (Equiv.Corr.lower fnCallP).m_globals[0]? = some g ∧
      g.g_typ = DTYPE_Base (DTYPE_I 32) := by rw [lower_fnCall]; exact ⟨_, rfl, rfl⟩
  obtain ⟨aid, base, -, -, hf1, hb1, hs1, -⟩ := hB1 0 g hg
  obtain ⟨aid', base', -, -, hf2, hb2, -, -⟩ := hB2 0 g hg
  rw [hf1] at hf2; cases hf2
  have hb1' := hle1.ι _ _ hb1
  have hb2' := hle2.ι _ _ hb2
  have hsz1 : 0 < μ1.size aid := by
    rw [hle1.size _ _ hb1, hs1, hgt]; decide +kernel
  obtain ⟨mb, hmb⟩ := hR1.bytesL aid 1 base k 0 hb1' hk1 hal hsz1
  have hoff : ((Z.ofInt (base.toInt + (0 : Nat))).toInt - base.toInt).toNat = 0 := by
    rw [Z.toInt_ofInt]; simp
  refine ⟨mb, ?_, ?_⟩
  · obtain ⟨a0, b, bs, k', e, hb, hk', -, -, hc, -⟩ := hR1.bytesV' _ _ _ hmb (VOnly.not_mapped hb1')
    cases e; rw [hb1'] at hb; cases hb; rw [hk1] at hk'; cases hk'
    have := hc hal; rw [hoff] at this; simpa [hsz] using this
  · obtain ⟨a0, b, bs, k', e, hb, hk', -, -, hc, -⟩ := hR2.bytesV' _ _ _ hmb (VOnly.not_mapped hb2')
    cases e; rw [hb2'] at hb; cases hb; rw [hk2] at hk'; cases hk'
    have := hc hal; rw [hoff] at this; simpa [hsz] using this

end MutT

namespace MutT
open LLVM2Lean FVM Equiv.Bridge Equiv.Whole.FnF4
open Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Numeric Equiv.Whole

/-- LLVM2Lean's final `@g` after `f(args)`: block 1 alive, of positive size, with byte 0 `.bits v pm`. -/
def gByte (v pm : BitVec 8) (s : IR.St) : Bool :=
  (match s.mem.meta? 1 with
   | some k => k.live == .alive && decide (0 < k.size)
   | none => false) &&
  (match s.mem.byteAt 1 0 with
   | .bits v' pm' => v' == v && pm' == pm
   | _ => false)

theorem gByte_sound {v pm : BitVec 8} {s : IR.St} (h : gByte v pm s = true) :
    ∃ k, s.mem.meta? 1 = some k ∧ k.live = .alive ∧ 0 < k.size ∧ s.mem.byteAt 1 0 = .bits v pm := by
  unfold gByte at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1 <;> try cases h1
  rename_i k hk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  split at h2 <;> try cases h2
  rename_i v' pm' hb
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨k, hk, h1.1, h1.2, hb⟩

set_option maxRecDepth 100000 in
theorem set7_final : (stOf (IR.Exec.run {} fnCallM (IR.Exec.callSetup fnCallM 0 argsL7) Orc.zero
    (fun _ _ _ => ()) 1000 ())).any (gByte 7#8 0#8) = true := by decide +kernel

theorem scalarCall_fnCall_set : ∃ fn, fnCallM.funcs[0]? = some fn ∧ ScalarCall fn ∧
    Equiv.Bridge.TyRel i32 fn.ty.ret ∧ ∀ ι, Equiv.Whole.RelEntry.ArgsRel ι argsV7 fn.ty.params argsL7 := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, fnCallM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.int 32], .int 32, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ScalarCall; rw [hty]
  refine ⟨⟨?_, ⟨32, rfl⟩, rfl⟩, .int 32, fun ι => ⟨rfl, rfl, ?_⟩⟩
  · intro t ht; simp at ht; exact ⟨32, ht⟩
  · intro j a t v ha ht hv
    match j, ha, ht, hv with
    | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 32, .int 32 _⟩

theorem meta_writeBytes (m : IR.Mem) (b o bs b') : (m.writeBytes b o bs).meta? b' = m.meta? b' := rfl

end MutT

/-- **Instance (F1)**: both calls of `@set(i32 7)` return (`VEndsAt`, and `runAt` at `Orc.zero`), so
`equiv_F4_call_mem`'s premises `hV` and `hL` hold on a real call, and its conclusion holds there:
an entry map, an extension relating the final memories (where `@g` holds 7 on both sides) and the
returned values. -/
theorem mem_fnCall_set7 :
    ∃ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
      (st : LLVM2Lean.IR.St),
      VEndsAt (runVCall fnCallP i32 "set" argsV7) sV v ∧
      LLVM2Lean.IR.runAt {} fnCallM 0 argsL7 FVM.Orc.zero = .ret l (.ok (.ret w), st) ∧
      ∃ μ0, EntryMap fnCallP fnCallM FVM.Orc.zero μ0 ∧
        ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι i32 v w := by
  obtain ⟨fn, hfn, hsc, hdt, hA⟩ := MutT.scalarCall_fnCall_set
  obtain ⟨l, st, hL⟩ := run_fnCall_set7_zero
  obtain ⟨g, hg, oV, hV, hAg⟩ := equiv_F4_call fnCallP fnCallM inF4_fnCall scalarParams_fnCall
    corrP_fnCall "set" 0 fn fnIdx_fnCall_set hfn hsc i32 hdt argsV7 argsL7
    (fun _ μ0 _ _ => hA μ0.ι) runHyp_fnCall_set7
  rw [fnIdx_fnCall_set] at hg; cases hg
  obtain ⟨μ0, -, hag⟩ := hAg FVM.Orc.zero (libOk_zero _ _)
  rw [hL] at hag
  obtain ⟨o, v, rfl⟩ : ∃ o v, oV = .fin o (.ret v) := by
    simp only [ObsL] at hag
    split at hag
    · rcases oV with ⟨o, e⟩ | c
      · cases e <;> simp [Agree, End.Agree] at hag
      · simp [Agree] at hag
    · rcases oV with ⟨o, e⟩ | c
      · cases e <;> simp [Agree, End.Agree, L.finish] at hag
        exact ⟨o, _, rfl⟩
      · simp [Agree] at hag
  obtain ⟨sV, hE⟩ := vEndsAt_of_obsV hV
  exact ⟨sV, v, l, _, st, hE, hL, equiv_F4_call_mem fnCallP fnCallM inF4_fnCall scalarParams_fnCall
    corrP_fnCall "set" 0 fn fnIdx_fnCall_set hfn hsc i32 hdt argsV7 argsL7
    (fun _ μ0 _ _ => hA μ0.ι) runHyp_fnCall_set7 FVM.Orc.zero (libOk_zero _ _) hE hL⟩

open MutT in
/-- **Mutation (F1)**: the memory conclusion bites. Take the real final states of `@set(i32 7)` and
overwrite byte 0 of `@g`'s block (block 1) in LLVM2Lean's final memory with 8. No extension `μ` of an
entry map relates Vellvm's final memory to the mutated one: the entry map sends `@g`'s allocation to
block 1 (`GlobalsBlk`), the extension keeps that, and Vellvm's byte there is 7. -/
theorem not_mem_fnCall_set7_mut :
    ∀ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
      (st : LLVM2Lean.IR.St),
      VEndsAt (runVCall fnCallP i32 "set" argsV7) sV v →
      LLVM2Lean.IR.runAt {} fnCallM 0 argsL7 FVM.Orc.zero = .ret l (.ok (.ret w), st) →
      ¬ ∃ μ0, EntryMap fnCallP fnCallM FVM.Orc.zero μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧
        MemRel μ sV.1 (st.mem.writeBytes 1 0 [.bits 8#8 0#8]) := by
  intro sV v l w st hV hL ⟨μ0, hE, μ, hle, hR⟩
  obtain ⟨fn, hfn, hsc, hdt, hA⟩ := scalarCall_fnCall_set
  obtain ⟨μ0', hE', μ', hle', hR', -⟩ := FnF4Glue.equiv_F4_call_mem fnCallP fnCallM inF4_fnCall
    scalarParams_fnCall corrP_fnCall "set" 0 fn fnIdx_fnCall_set hfn hsc i32 hdt argsV7 argsL7
    (fun _ μ0 _ _ => hA μ0.ι) runHyp_fnCall_set7 FVM.Orc.zero (libOk_zero _ _) hV hL
  obtain ⟨k, hk, hal, hsz, hb⟩ := gByte_sound (st_of_run set7_final hL)
  obtain ⟨mb, hc', hc⟩ := g_cells hE' hE hle' hle hR' hR hk (by rw [meta_writeBytes]; exact hk) hal hsz
  rw [hb] at hc'
  rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at hc
  simp only [Equiv.Bridge.CellRel] at hc hc'
  rcases hc' with h1 | ⟨-, -, -, h1⟩
  · rcases hc with h2 | ⟨-, -, -, h2⟩
    · have := byteRel_bits_det h1 (by simpa using h2); exact absurd this (by decide)
    · simp at h2
  · cases h1

theorem fnIdx_fnCall_setp : fnIdx fnCallM "setp" = some 2 := by decide +kernel
/-- Vellvm's `(i32 INT_MAX)`. -/
abbrev argsVMax : List (dtyp × dvalue) := [(i32, DVALUE_I 32 (Integers.repr 32 2147483647))]
/-- LLVM2Lean's `(i32 INT_MAX)`. -/
abbrev argsLMax : List LLVM2Lean.IR.Val := [.int 32 (.val 2147483647#32)]

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@setp(i32 INT_MAX)` at `Orc.zero` returns `i32 0` (evaluated in the kernel):
the mutation's `runAt` premise is satisfiable. -/
theorem run_fnCall_setp_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} fnCallM 2 argsLMax FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 0#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-! ### `runHyp_fnCall_setpMax`: the three positions of `@setp`'s run -/

namespace SetpH
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
set_option maxRecDepth 10000

/-! ### Generic: a position of F4's machine without a call at its head -/

/-- A bound global evaluates to its binding (`BadLogGlobalsExamples.evalTo_global`). -/
theorem evalTo_global {F : FTab} {t : Option dtyp} {x : raw_id} {s : FusedS} {v : dvalue}
    (h : Maps.lookup x (globals s) = some v) : EvalTo F t (EXP_Ident (ID_Global x)) s v := by
  intro T O r _ k
  rw [Equiv.Sim.Call.denote_exp'_global]
  simp only [bind_vis, bind_ret_l]
  exact r.gread x _ s v h

/-- **A load or store through a global**, in range and aligned against its log entry, is not
`Bad` (`RunHypF3Pairs.access_bad_ok` with a global operand). -/
theorem access_global_not_bad {F : FTab} {x : VPos} {t : dtyp} {k : N} {gid : raw_id} (a : Z) (aid : N)
    (le : LogE)
    (hA : headAccess x = some (t, k, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global gid)))
    (hl : Maps.lookup gid (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : x.log aid = some le) (h0 : 0 ≤ a.toInt)
    (hhi : a.toInt + ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat : Int) ≤ 2 ^ 64)
    (hin : inAlloc (a.toInt - le.base.toInt) (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      le.size.toNat = true)
    (hal : k.toNat ∣ le.align.toNat ∧ (k.toNat : Int) ∣ a.toInt - le.base.toInt) : ¬ Bad F x := by
  exact FnCallRH.access_bad_okE a aid le hA (evalTo_global hl) hlog h0 hhi hin hal

/-- **A `VStep4` from a non-call, non-library, non-`alloca` head drops it**, keeping the callers,
the log and the global environment. -/
theorem vstep4_drop {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (hli : libIntr? i = none)
    (hla : ∀ s s' l l', logAfter F i s s' l l' → l' = l)
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ s', y = ⟨{ fr with code := c }, cs, s', log⟩ ∧ s'.2.2 = s.2.2 := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, hg⟩
  · obtain ⟨s', log', rfl, -, hl'⟩ := Equiv.Whole.RunHypF3Ctl.vstep_instr_inv hc hnc hv
    cases hla _ _ _ _ hl'
    exact ⟨s', rfl, hg⟩
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' hn =>
      rw [hc] at hc'; cases hc'; rw [hli] at hn; cases hn
    | io _ _ _ _ _ _ s' _ _ _ _ _ _ _ _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨s', rfl, hg⟩

/-- No `VStep4` from the end of a function's code when its terminator is a `ret` and there is no
caller. -/
theorem vstep4_ret_nil {q : mcfg dtyp} {F : FTab} {fr : VFrm} {s : FusedS} {log : N → Option LogE}
    {y : VPos} (hc : fr.code = []) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret (dt, op)), md)) : ¬ VStep4 q F ⟨fr, [], s, log⟩ y := by
  exact FnCallRH.vstep4_ret_nil hc iid dt op md ht

/-- **Clauses 2–6 of `RunHypF4` at a position without a `call` at its head**, on a module whose
globals are all non-`constant`. -/
theorem rest_of_noCall {q : mcfg dtyp} {F : FTab} {x : VPos}
    (hg : ∀ g ∈ q.m_globals, g.g_constant = false)
    (hnc : ∀ i c, x.top.code = i :: c → isCall i = false) :
    ¬ BadConstWrite q F x ∧ ¬ BadBoundMalloc F x ∧ ¬ BadPutsByte F x ∧
      ¬ BadIntrAccess q F x ∧ ¬ BadFree F x := by
  refine ⟨?_, FnCallRH.rest_noCall hnc⟩
  rintro ⟨_, _, _, _, _, _, _, _, g, -, -, -, hgm, hc, -⟩
  rw [hg g hgm] at hc; cases hc

/-! ### `@setp` -/

def setpDf : definition dtyp (cfg dtyp) := fnCallV.m_definitions[2]!
def setpB0 : block dtyp := (blks (df_instrs setpDf))[0]!
def gG : global dtyp := fnCallV.m_globals[0]!
abbrev al4 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
abbrev gOp : exp dtyp := EXP_Ident (ID_Global (Name (string% "g")))

theorem fdefs : fnCallV.m_definitions =
    [fnCallV.m_definitions[0]!, fnCallV.m_definitions[1]!, setpDf, fnCallV.m_definitions[3]!] := rfl
theorem fglobs : ∃ gA, fnCallV.m_globals = [gG, gA] := ⟨_, rfl⟩
theorem gG_facts : gG.g_ident = Name (string% "g") ∧ gG.g_typ = i32 := ⟨rfl, rfl⟩
theorem noConst : ∀ g ∈ (Equiv.Corr.lower fnCallP).m_globals, g.g_constant = false := by
  rw [lower_fnCall]; decide +kernel

theorem setpFacts : RM.find (init (df_instrs setpDf)) (ocfg_map (blks (df_instrs setpDf))) = some setpB0 ∧
    ∃ iA n ev mdS, setpB0.blk_code = [iA, ((IVoid n, INSTR_Store (i32, ev) (DTYPE_Base DTYPE_Pointer, gOp) [al4]), mdS)] ∧
      Equiv.Whole.RunHypF3NoMem.noMemI iA = true ∧ isCall iA = false ∧ libIntr? iA = none ∧
      (∀ F s s' l l', logAfter F iA s s' l l' → l' = l) ∧
    ∃ iid dt op mdT, setpB0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, _, _, _, _, rfl, rfl, rfl, rfl, fun _ _ _ _ _ h => h, _, _, _, _, rfl⟩

/-- `@setp` is the only definition of `fn_call.ll` named `setp`. -/
theorem setp_unique (d : definition dtyp (cfg dtyp)) (hd : d ∈ (Equiv.Corr.lower fnCallP).m_definitions)
    (hn : dc_name (df_prototype d) = Name (string.ofString "setp")) : d = setpDf := by
  rw [lower_fnCall, fdefs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact absurd hn (by decide +kernel)
  · exact absurd hn (by decide +kernel)
  · rfl
  · exact absurd hn (by decide +kernel)

/-- **`@g` at the call's entry state**: bound to a pointer at a positive address, far below `2^63`. -/
theorem g_entry {s0 : FusedS} (hV : VPreCall (Equiv.Corr.lower fnCallP) s0) :
    ∃ a aid, Maps.lookup (Name (string% "g")) s0.2.2 = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      0 < a.toInt ∧ a.toInt + 8 < 2 ^ 63 := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_fnCall corrP_fnCall
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 fnCallP inF4_fnCall
  obtain ⟨sD, sA, ysD, ysG, ws, hSp⟩ := Equiv.Ops.MemInvInitF4.vpreC_split hM hba hV
  have hlow := Equiv.Ops.MemInvInitF4.globalsLow_call hM hba hV (Equiv.Corr.lower_F4 fnCallP inF4_fnCall)
  have h0 : 0 < (Equiv.Corr.lower fnCallP).m_globals.length := by rw [lower_fnCall]; decide
  obtain ⟨y, -, hl, -, hpos⟩ := hSp.glob 0 h0
  have e : (Equiv.Corr.lower fnCallP).m_globals[0]'h0 = gG := by
    have : (Equiv.Corr.lower fnCallP).m_globals[0]? = some gG := by rw [lower_fnCall]; rfl
    rw [List.getElem?_eq_getElem h0] at this; exact Option.some.inj this
  rw [e] at hl
  have hmem : gG ∈ (Equiv.Corr.lower fnCallP).m_globals := by
    rw [← e]; exact List.getElem_mem h0
  have hb := hlow gG hmem _ _ hl
  have hss : Equiv.Ops.MainEntryF4.SS gG.g_typ = 4 := by decide +kernel
  rw [hss] at hb
  exact ⟨_, _, hl, hpos, by omega⟩

/-- `logG`'s entry at `@g`'s allocation, at a position with an empty log: `@g`'s address, 4 bytes,
alignment 4. -/
theorem logG_g (x : VPos) (a : Z) (aid : N)
    (hg : Maps.lookup (Name (string% "g")) (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hl : x.log aid = none) :
    logG (Equiv.Corr.lower fnCallP) x aid = some ⟨a, 4, 4⟩ := by
  obtain ⟨gA, hgs⟩ := fglobs
  have hg' : Maps.lookup gG.g_ident (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := hg
  simp only [logG, hl, Option.none_or, globalLogE, lower_fnCall, hgs, List.findSome?_cons, hg']
  have h4 : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp gG.g_typ = 4 := by decide +kernel
  have hd : declAlign gG.g_typ [] = 4 := by decide +kernel
  simp [ptrOf, Equiv.Bridge.VPtr.aid?, h4, hd]

/-- **Every `Reach4Call` position of `@setp(i32 INT_MAX)`**: not `Bad` over `logG`, and no `call`
at its head. The positions are `@setp`'s entry (the `add nsw`), the `store` to `@g` and the `ret`. -/
theorem reach_facts (F : FTab) (x : VPos) (hx : Reach4Call fnCallP i32 "setp" argsVMax F x) :
    ¬ Bad F (withLogG (Equiv.Corr.lower fnCallP) x) ∧ ∀ i c, x.top.code = i :: c → isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, hV, rfl⟩ := hx
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb0, -, -, -, rfl⟩ := hE
  cases setp_unique df hdf hn
  obtain ⟨hfind, iA, n, ev, mdS, hcode, hnmA, hncA, hliA, hlaA, iid, dt, op, mdT, hterm⟩ := setpFacts
  rw [hfind] at hb0; cases hb0
  obtain ⟨a, aid, hgl, hpos, hhi⟩ := g_entry hV
  -- the global environment and the log never change along the run
  have hlogA : ∀ y : VPos, y.st.2.2 = s0.2.2 → y.log = (fun _ => none) →
      (withLogG (Equiv.Corr.lower fnCallP) y).log aid = some ⟨a, 4, 4⟩ := by
    intro y hy hl
    exact logG_g y a aid (by show Maps.lookup _ y.st.2.2 = _; rw [hy]; exact hgl) (by rw [hl])
  have hc0 : (entryFrm setpDf setpB0 (some va)).code = iA ::
      [((IVoid n, INSTR_Store (i32, ev) (DTYPE_Base DTYPE_Pointer, gOp) [al4]), mdS)] := hcode
  -- position 0: the `add nsw`
  cases hS with
  | refl =>
    refine ⟨Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem fun i c h => ?_, fun i c h => ?_⟩
    · have h' : (entryFrm setpDf setpB0 (some va)).code = i :: c := h
      rw [hc0] at h'; cases h'; exact hnmA
    · have h' : (entryFrm setpDf setpB0 (some va)).code = i :: c := h
      rw [hc0] at h'; cases h'; exact hncA
  | step h1 hs =>
  obtain ⟨s1, rfl, hg1⟩ := vstep4_drop hc0 hncA hliA (hlaA F) h1
  -- position 1: the `store` to `@g`
  cases hs with
  | refl =>
    refine ⟨fun hb => ?_, fun i c h => by cases h; rfl⟩
    have hA : headAccess (withLogG (Equiv.Corr.lower fnCallP) ⟨{ entryFrm setpDf setpB0 (some va) with
        code := [((IVoid n, INSTR_Store (i32, ev) (DTYPE_Base DTYPE_Pointer, gOp) [al4]), mdS)] }, [], s1,
        fun _ => none⟩) = some (i32, 4, DTYPE_Base DTYPE_Pointer, gOp) := by
      show some (i32, accAlign i32 [al4], _, gOp) = _
      rw [show accAlign i32 [al4] = 4 by decide +kernel]
    refine access_global_not_bad a aid ⟨a, 4, 4⟩ hA
      (by show Maps.lookup _ s1.2.2 = _; rw [hg1]; exact hgl)
      (hlogA _ hg1 rfl) (by omega)
      (by rw [show (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 by decide +kernel]; push_cast; omega)
      (by rw [show (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 by decide +kernel]; simp [inAlloc])
      (by simp) hb
  | step h2 hs =>
  obtain ⟨s2, rfl, hg2⟩ := vstep4_drop rfl rfl rfl (fun _ _ _ _ h => by simpa [logAfter] using h) h2
  -- position 2: the `ret`; no further step
  cases hs with
  | refl =>
    refine ⟨Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem ?_, ?_⟩
    · intro i c h; exact absurd h (by simp [withLogG])
    · intro i c h; exact absurd h (by simp)
  | step h3 _ => exact absurd h3 (vstep4_ret_nil rfl iid dt op mdT hterm)

end SetpH

open SetpH in
/-- The run hypotheses hold for `@setp(i32 INT_MAX)` (the premise `not_mem_fnCall_setp_pad` uses, the
same shape as `runHyp_fnCall_set7`: one `add nsw`, one store of poison to `@g`, no bad position). -/
theorem runHyp_fnCall_setpMax : RunHypF4Call fnCallP i32 "setp" argsVMax := by
  exact ⟨fun F x hx => (reach_facts F x hx).1,
    fun F x hx => (rest_of_noCall noConst (reach_facts F x hx).2).1,
    fun F x hx => (rest_of_noCall noConst (reach_facts F x hx).2).2.1,
    fun F x hx => (rest_of_noCall noConst (reach_facts F x hx).2).2.2.1,
    fun F x hx => (rest_of_noCall noConst (reach_facts F x hx).2).2.2.2.1,
    fun F x hx => (rest_of_noCall noConst (reach_facts F x hx).2).2.2.2.2⟩

namespace MutT
open LLVM2Lean FVM Equiv.Whole.FnF4

set_option maxRecDepth 100000 in
theorem setp_final : (stOf (IR.Exec.run {} fnCallM (IR.Exec.callSetup fnCallM 2 argsLMax) Orc.zero
    (fun _ _ _ => ()) 1000 ())).any (gByte 0#8 0xFF#8) = true := by decide +kernel

theorem scalarCall_fnCall_setp : ∃ fn, fnCallM.funcs[2]? = some fn ∧ ScalarCall fn ∧
    Equiv.Bridge.TyRel i32 fn.ty.ret ∧ ∀ ι, ArgsRel ι argsVMax fn.ty.params argsLMax := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, fnCallM.funcs[2]? = some fn ∧
      fn.ty = ⟨[.int 32], .int 32, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold ScalarCall; rw [hty]
  refine ⟨⟨?_, ⟨32, rfl⟩, rfl⟩, .int 32, fun ι => ⟨rfl, rfl, ?_⟩⟩
  · intro t ht; simp at ht; exact ⟨32, ht⟩
  · intro j a t v ha ht hv
    match j, ha, ht, hv with
    | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 32, .int 32 _⟩

end MutT

open MutT in
/-- **Mutation (the padding is pinned)**: `@setp(i32 INT_MAX)` stores poison
to `@g` on both sides. Replace byte 0 of `@g`'s block in LLVM2Lean's final memory by `.bits 0 0`. No
extension of an entry map relates Vellvm's poison byte to it: `EntryMap` fixes `μ0.pad = padF4 m`,
which is false on `@g` (an `i32` has no padding), so `CellRel`'s slack does not apply. With a free
`μ0.pad` this mutation would be accepted. -/
theorem not_mem_fnCall_setp_pad :
    ∀ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
      (st : LLVM2Lean.IR.St),
      VEndsAt (runVCall fnCallP i32 "setp" argsVMax) sV v →
      LLVM2Lean.IR.runAt {} fnCallM 2 argsLMax FVM.Orc.zero = .ret l (.ok (.ret w), st) →
      ¬ ∃ μ0, EntryMap fnCallP fnCallM FVM.Orc.zero μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧
        MemRel μ sV.1 (st.mem.writeBytes 1 0 [.bits 0#8 0#8]) := by
  intro sV v l w st hV hL ⟨μ0, hE, μ, hle, hR⟩
  obtain ⟨fn, hfn, hsc, hdt, hA⟩ := scalarCall_fnCall_setp
  obtain ⟨μ0', hE', μ', hle', hR', -⟩ := FnF4Glue.equiv_F4_call_mem fnCallP fnCallM inF4_fnCall
    scalarParams_fnCall corrP_fnCall "setp" 2 fn fnIdx_fnCall_setp hfn hsc i32 hdt argsVMax argsLMax
    (fun _ μ0 _ _ => hA μ0.ι) runHyp_fnCall_setpMax FVM.Orc.zero (libOk_zero _ _) hV hL
  obtain ⟨k, hk, hal, hsz, hb⟩ := gByte_sound (st_of_run setp_final hL)
  obtain ⟨mb, hc', hc⟩ := g_cells hE' hE hle' hle hR' hR hk (by rw [meta_writeBytes]; exact hk) hal hsz
  have hpad : μ.pad 1 0 = false := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := hE
    rw [hle.pad, hp]; decide +kernel
  rw [hb] at hc'
  rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at hc
  simp only [Equiv.Bridge.CellRel, hpad] at hc hc'
  rcases hc' with h1 | ⟨-, -, -, h1⟩
  · rcases hc with h2 | ⟨h2, -⟩
    · exact byteRel_poison_zero h1 (by decide) (by simpa using h2)
    · cases h2
  · cases h1

/-! ## N2: the run hypotheses are scoped to the arguments

`@get(i64 %i)` loads 4 bytes at offset `4·i` of `@a` (8 bytes). With `i = 1` the call's run has no bad
position; with `i = 5` the load at offset 20 is past Vellvm's allocation (`BadAllocEnd`), so
`RunHypF4Call` fails for that call, on the same function. -/

/-- **Instance**: the run hypotheses hold for `@get(i64 1)`. -/
theorem runHyp_fnCall_get1 : RunHypF4Call fnCallP i32 "get" (argsVI 1) :=
  FnCallRH.runHyp_fnCall_get1'


set_option maxRecDepth 10000 in
open ITree Vellvm.Syntax.CFG Vellvm.Semantics.InterpretationStack Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Get5 in
open Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps Equiv.Sim Equiv.Sim.VInstr Vellvm.Semantics.EOU in
/-- **Mutation**: the run hypotheses fail for `@get(i64 5)`. -/
theorem not_runHyp_fnCall_get5 : ¬ RunHypF4Call fnCallP i32 "get" (argsVI 5) := by
  intro hH
  obtain ⟨hfind, hargs, md1, md2, hcode⟩ := getFacts
  have hdf : getDf ∈ (Equiv.Corr.lower fnCallP).m_definitions := by
    obtain ⟨d0, d2, d3, e⟩ := fdefs; rw [lower_fnCall, e]; simp
  obtain ⟨F, fv, s0, -, -, -, -, -, -, -, hP, -, hR0⟩ :=
    Equiv.Whole.FnF4VEnt.vent_F4 fnCallP fnCallM inF4_fnCall corrP_fnCall i32 "get" (argsVI 5) getDf getB0
      hdf (by with_unfolding_all rfl) hfind (by rw [hargs]; rfl)
  obtain ⟨μ0, s0', sL, hV', -, -, -, hBlk, -⟩ := entryMap_F4 fnCallP fnCallM inF4_fnCall corrP_fnCall FVM.Orc.zero
  cases vPreCall_det hP.1 hV'
  obtain ⟨aidG, baseG, -, -, hgG, hbG, -⟩ := hBlk 0 gG (by rw [lower_fnCall, fglobs]; rfl)
  obtain ⟨aid, base, -, -, hgA, hbA, -⟩ := hBlk 1 gA (by rw [lower_fnCall, fglobs]; rfl)
  have hne : aidG ≠ aid := by rintro rfl; rw [hbG] at hbA; cases hbA
  let x0 := Equiv.Whole.FnF4VEnt.callPos getDf getB0 s0 (argsVI 5)
  have hi : Maps.lookup iId (locals x0.st) = some v5 := by
    show Maps.lookup iId (locals (callSt s0 getDf (argsVI 5))) = some v5
    simp only [locals, callSt, argFrame, hargs, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil]
    exact RMLaw.lookup_add_eq _ _ _
  have hga : Maps.lookup (Name (string% "a")) (globals x0.st) = some (Equiv.Ops.vptr (base, some [aid])) := hgA
  obtain ⟨a', ha', hrun⟩ := gepA_step F md1 x0.top.va x0.st base aid hga hi
  let s1 := withLocals x0.st (Maps.add qId (Equiv.Ops.vptr (a', some [aid])) (locals x0.st))
  let x1 : VPos := ⟨{ x0.top with code := [((IId (Name (string% "x")), aLd), md2)] }, [], s1, fun _ => none⟩
  have st1 : VStep (Equiv.Corr.lower fnCallP) F x0 x1 :=
    VStep.instr x0.top _ _ [] x0.st s1 (fun _ => none) (fun _ => none)
      (by show getB0.blk_code = _; rw [hcode]) rfl hrun rfl
  have hn0 : NoLibHead (Equiv.Corr.lower fnCallP) x0 := by
    intro i c' h
    have h' : getB0.blk_code = i :: c' := h
    rw [hcode] at h'
    injection h' with h1; subst h1; rw [lower_fnCall]; exact ⟨rfl, by with_unfolding_all rfl⟩
  obtain ⟨fv', a0, s00, y0, hT, hE, hS, hP'⟩ := hR0
  have hR1 : Reach4Call fnCallP i32 "get" (argsVI 5) F x1 :=
    ⟨fv', a0, s00, y0, hT, hE, hS.trans (.step ⟨.inl ⟨st1, hn0⟩, rfl⟩ (.refl _)), hP'⟩
  apply hH.1 F x1 hR1
  have hlog : (withLogG (Equiv.Corr.lower fnCallP) x1).log aid =
      some ⟨base, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp gA.g_typ,
        declAlign gA.g_typ []⟩ := by
    have hgG' : Maps.lookup gG.g_ident (globals x1.st) = some (Equiv.Ops.vptr (baseG, some [aidG])) := hgG
    have hgA' : Maps.lookup gA.g_ident (globals x1.st) = some (Equiv.Ops.vptr (base, some [aid])) := hgA
    simp only [withLogG, logG, globalLogE, lower_fnCall, fglobs, List.findSome?_cons, hgG', hgA']
    simp [ptrOf, Equiv.Bridge.VPtr.aid?, hne]; rfl
  refine .inl (.inr ⟨i32, _, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local qId), Equiv.Ops.vptr (a', some [aid]),
    a', aid, _, rfl, ?_, rfl, hlog, ?_⟩)
  · intro T O r _ k
    exact VRun_atom r _ _ k _ _ (RMLaw.lookup_add_eq _ _ _)
  · have : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
    have h8 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp gA.g_typ).toNat = 8 := by decide +kernel
    rw [this, h8, ha']
    simp [inAlloc]; omega

end Equiv.Whole.FnF4Examples
