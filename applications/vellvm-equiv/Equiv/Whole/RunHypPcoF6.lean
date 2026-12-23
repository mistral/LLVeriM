import Equiv.Whole.ReachTwoFrameF6
import Equiv.Whole.F6Examples
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.F6RunHypInstF4

/-!
# `RunHypF6` for `ptr_callee_out.ll`

The corpus facts for `ptr_callee_out.ll` (`pcoP`/`pcoV`/`pcoM`, `inF6_pco`, `corrP_pco`) and its
two-frame shape (`@main` calling `@put`/`@get`): `pco_hyp : TwoFrameHyp`, `pco_entry`,
`pco_twoFrame`, `PcoShape`/`pco_shape`. The closed result `runHypF6_pco : RunHypF6 pcoP` is in
`RunHypPcoF6Main`.
-/

namespace Equiv.Whole.RunHypPcoF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
set_option linter.unusedSimpArgs false

/-- `ptr_callee_out.ll`, Vellvm's parse (the same `vellvm_ast%` path as
`ArgvStrSimTopPcoExamples.pcoP`, so the two are defeq). -/
def pcoP : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll.v.ast"
/-- `ptr_callee_out.ll`, lowered by Vellvm. -/
def pcoV : VProg := vellvm_prog% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll.v.ast"
/-- `ptr_callee_out.ll`, LLVM2Lean's module. -/
def pcoM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll"

theorem inF6_pco : Equiv.Fragment.InF6 pcoP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_pco : lower pcoP = pcoV := by
  have h0 : rid_lookup (Name (string% "put")) (callee_attrs pcoP) = some ([], [[], []]) := rfl
  have h1 : rid_lookup (Name (string% "get")) (callee_attrs pcoP) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "main")) (callee_attrs pcoP) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs pcoP = C at h0 h1 h2 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2
  simp [h0, h1, h2, pcoP, pcoV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata, ft_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs, Function.comp, rid_lookup, RM.find,
    List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil,
    List.filter_cons]

theorem corrP_pco : CorrP pcoP pcoM :=
  ⟨lower_pco ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

section facts
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 pId)
open Equiv.Whole.F6PtrMixRun (locE)
open Equiv.Whole.F6RunHypInst (vId)

abbrev putName : raw_id := Name (string% "put")
abbrev getName : raw_id := Name (string% "get")
abbrev outId : raw_id := Name (string% "out")
abbrev slotId : raw_id := Name (string% "slot")
abbrev argcId : raw_id := Name (string% "argc")
abbrev argvId : raw_id := Name (string% "argv")

def putDf : definition dtyp (cfg dtyp) := pcoV.m_definitions[0]!
def getDf : definition dtyp (cfg dtyp) := pcoV.m_definitions[1]!
def mainDf : definition dtyp (cfg dtyp) := pcoV.m_definitions[2]!
def putB0 : block dtyp := (blks (df_instrs putDf))[0]!
def getB0 : block dtyp := (blks (df_instrs getDf))[0]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!

/-- The call of `@put` in `@main`. -/
abbrev callPut (md : List (metadata dtyp)) : VInstrT :=
  ((IVoid 1, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global putName))
    [((ptrT, locE slotId), []), ((ptrT, locE xId), [])] [] []), md)

/-- The call of `@get` in `@main`. -/
abbrev callGet (md : List (metadata dtyp)) : VInstrT :=
  ((IId vId, INSTR_Call (i32, EXP_Ident (ID_Global getName)) [((ptrT, locE slotId), [])] [] []), md)

set_option maxRecDepth 10000 in
theorem pco_facts : pcoV.m_definitions = [putDf, getDf, mainDf] ∧ pcoV.m_globals = [] ∧
    pcoV.m_declarations = [] ∧
    RM.find (init (df_instrs putDf)) (ocfg_map (blks (df_instrs putDf))) = some putB0 ∧
    RM.find (init (df_instrs getDf)) (ocfg_map (blks (df_instrs getDf))) = some getB0 ∧
    RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    df_args putDf = [outId, xId] ∧ df_args getDf = [slotId] ∧ df_args mainDf = [argcId, argvId] ∧
    dc_name (df_prototype putDf) = putName ∧ dc_name (df_prototype getDf) = getName ∧
    dc_name (df_prototype mainDf) = Name (string.ofString "main") ∧
    blks (df_instrs putDf) = [putB0] ∧ blks (df_instrs getDf) = [getB0] ∧
    blks (df_instrs mainDf) = [mainB0] ∧
    (∃ mdS, putB0.blk_code = [((IVoid 0, INSTR_Store (ptrT, locE xId) (ptrT, locE outId) [al8]), mdS)]) ∧
    (∃ m1 m2, getB0.blk_code =
      [((IId pId, INSTR_Load ptrT (ptrT, locE slotId) [al8]), m1),
       ((IId vId, INSTR_Load i32 (ptrT, locE pId) [al4]), m2)]) ∧
    ∃ m1 m2 m3 mdP mdG, mainB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), m1),
       ((IId slotId, INSTR_Alloca ptrT [al8]), m2),
       ((IVoid 0, INSTR_Store (i32, locE argcId) (ptrT, locE xId) [al4]), m3),
       callPut mdP, callGet mdG] :=
  ⟨by unfold putDf getDf mainDf pcoV; rfl, rfl, rfl, rfl, rfl, rfl,
    by unfold putDf pcoV; rfl, by unfold getDf pcoV; rfl, by unfold mainDf pcoV; rfl,
    by unfold putDf pcoV; rfl, by unfold getDf pcoV; rfl,
    by rw [Equiv.Sim.VMainF1.main_str]; unfold mainDf pcoV; rfl,
    by unfold putB0 putDf pcoV; rfl, by unfold getB0 getDf pcoV; rfl, by unfold mainB0 mainDf pcoV; rfl,
    ⟨_, rfl⟩, ⟨_, _, rfl⟩, _, _, _, _, _, rfl⟩

/-! ## ptr_callee_out is a two-frame program -/

theorem putName_ne_main : putName ≠ Name (string.ofString "main") := by decide +kernel
theorem getName_ne_main : getName ≠ Name (string.ofString "main") := by decide +kernel

/-- `@main`'s calls name `@put` or `@get`. -/
theorem main_call_putGet {i : VInstrT} {id : instr_id} {dt : dtyp} {n : raw_id}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    (hi : i = ((id, INSTR_Call (dt, EXP_Ident (ID_Global n)) args anns obs), md))
    (h : ∃ b ∈ blks (df_instrs mainDf), i ∈ b.blk_code) : n = putName ∨ n = getName := by
  obtain ⟨b, hb, hi'⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hbl, -, -, m1, m2, m3, mdP, mdG, hm⟩ := pco_facts
  rw [hbl, List.mem_singleton] at hb
  subst hb; rw [hm] at hi'; subst hi
  simp [callPut, callGet] at hi'
  rcases hi' with h | h
  · exact .inl h.1.2.1.2
  · exact .inr h.1.2.1.2

/-- `@put`'s and `@get`'s code has no call. -/
theorem putGet_noCall {i : VInstrT}
    (h : (∃ b ∈ blks (df_instrs putDf), i ∈ b.blk_code) ∨ ∃ b ∈ blks (df_instrs getDf), i ∈ b.blk_code) :
    isCall i = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpb, hgb, -, ⟨mdS, hp⟩, ⟨g1, g2, hg⟩, -⟩ := pco_facts
  rcases h with ⟨b, hb, hi⟩ | ⟨b, hb, hi⟩
  · rw [hpb, List.mem_singleton] at hb; subst hb; rw [hp, List.mem_singleton] at hi; subst hi; rfl
  · rw [hgb, List.mem_singleton] at hb; subst hb; rw [hg] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl

/-- The callee frames: `@put`'s or `@get`'s. -/
def InCallee (fr : VFrm) : Prop := InDef putDf fr ∨ InDef getDf fr

/-- **The closure hypotheses at ptr_callee_out**: `@main`'s frames call only `@put` and `@get`,
whose frames call nothing. -/
theorem pco_hyp : TwoFrameHyp (lower pcoP) (InDef mainDf) InCallee where
  mDrop _ _ _ h hc := h.drop hc
  mJump _ _ _ h _ hb := h.jump hb
  gDrop _ _ _ h hc := h.elim (fun h => .inl (h.drop hc)) (fun h => .inr (h.drop hc))
  gJump _ _ _ h _ hb := h.elim (fun h => .inl (h.jump hb)) (fun h => .inr (h.jump hb))
  call fr id dt dfg args anns obs md c b0 va hM hc hdm hb0 := by
    have hn := main_call_putGet rfl (inDef_mem hM hc)
    obtain ⟨hdefs, -⟩ := pco_facts
    rw [lower_pco, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmain, -⟩ := pco_facts
    rcases hdm with rfl | rfl | rfl
    · exact .inl (InDef.entry hb0 va)
    · exact .inr (InDef.entry hb0 va)
    · rcases hn with hn | hn
      · exact absurd (hn ▸ hmain) putName_ne_main
      · exact absurd (hn ▸ hmain) getName_ne_main
  gNoCall fr i c hG hc hcall _ _ := by
    rw [putGet_noCall (hG.elim (fun h => .inl (inDef_mem h hc)) (fun h => .inr (inDef_mem h hc)))] at hcall
    cases hcall

theorem pco_entry (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hdf : df ∈ (lower pcoP).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    InDef mainDf (entryFrm df b0 va) := by
  obtain ⟨hdefs, -, -, -, -, -, -, -, -, hp, hg, -⟩ := pco_facts
  rw [lower_pco, hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl | rfl
  · exact absurd (hp ▸ hn) putName_ne_main
  · exact absurd (hg ▸ hn) getName_ne_main
  · exact InDef.entry hb va

/-- **Every reached position of ptr_callee_out is a two-frame position.** -/
theorem pco_twoFrame {F : FTab} {x : VPos} (h : Reach6 pcoP F x) :
    TwoFrameInv (InDef mainDf) InCallee x :=
  twoFrame_reach pco_hyp pco_entry h

/-- **The code shape at a position of ptr_callee_out**: a terminator, or a suffix of the block
of `@main`, `@put` or `@get`. -/
def PcoShape (x : VPos) : Prop :=
  x.top.code = [] ∨ (∃ k, x.top.code = mainB0.blk_code.drop k) ∨
    (∃ k, x.top.code = putB0.blk_code.drop k) ∨ ∃ k, x.top.code = getB0.blk_code.drop k

theorem pco_shape {F : FTab} {x : VPos} (h : Reach6 pcoP F x) : PcoShape x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpb, hgb, hbl, -⟩ := pco_facts
  have htop : InDef mainDf x.top ∨ InCallee x.top := by
    rcases pco_twoFrame h with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
    · exact .inl hM
    · exact .inr hG
  rcases htop with hM | hG | hG
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
    rw [hbl, List.mem_singleton] at hb; subst hb
    exact .inr (.inl ⟨k, hk⟩)
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
    rw [hpb, List.mem_singleton] at hb; subst hb
    exact .inr (.inr (.inl ⟨k, hk⟩))
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
    rw [hgb, List.mem_singleton] at hb; subst hb
    exact .inr (.inr (.inr ⟨k, hk⟩))

end facts
end corpus
end Equiv.Whole.RunHypPcoF6
