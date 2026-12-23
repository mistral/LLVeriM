import Equiv.Whole.RunHypG8retF6
import Equiv.Whole.F6TypingProof
import Equiv.Whole.RelF4Walk
import Equiv.Whole.ExamplesRunF5Call

/-!
# `RunHypF6` for `g8_phi2.ll`

`g8_phi2.ll` (`fixtures/f6-g8/`, `phiP`) has two definitions:
`define ptr @id(ptr %p) { ret ptr %p }` and `@main`, whose six blocks are
- `entry`: `%a = alloca i32, align 4`, `%x = ptrtoint ptr %a to i64`, `%c0 = icmp ne i64 %x, 0`,
  `br i1 %c0, %wild, %prov`;
- `wild`: `%p = inttoptr i64 %x to ptr`, `br %join`;
- `prov`: `br %join`;
- `join`: `%q = phi ptr [%p, %wild], [%a, %prov]`, `%r = call ptr @id(ptr %q)`,
  `%y = ptrtoint ptr %r to i64`, `%c = icmp eq i64 %y, %x`, `br i1 %c, %yes, %no`;
- `yes`/`no`: `ret i32 7` / `ret i32 9`.

So a pointer merged by a `phi` (a wildcard from `inttoptr`, or `%a`'s own pointer) is passed to a
defined function and returned. Nothing is accessed: no `load`, `store`, `getelementptr`, global or
memory intrinsic.

**Route** (as `RunHypG8retF6` + `RunHypG8retF6State`, over `ReachTwoFrameF6`'s shared two-frame
lemmas):
* `phi_twoFrame`/`phi_shape` (`twoFrame_reach` with `phi_hyp`): every reached top frame runs a
  suffix of `@main`'s `entry`, `wild` or `join` code, or empty code (`@id`, `prov`, `yes`, `no`,
  or a terminator).
* `phi_heads`: the eight head shapes. Every clause except AddrAdmissible's `alloca` arm and F4's
  `BadBound` is syntactic over them. F4's `BadPutsByte` is `ExamplesRunF5Call.putsDefined_of_defCalls`
  (the only call names the definition `@id`), so no state fact about `%q` is needed.
* `G8phi2State x`: at `@main`'s `entry` code, Vellvm's keys are below some `B` with
  `1 ≤ B ≤ 2^20`. `reach_g8phi2State` proves it at every reached position: no step lands on
  `entry`'s code (`not_step_into_entry`), since an instruction or library step shortens code of
  length at most 3, a call enters `@id` (empty code), a return resumes the caller after a call
  (code of length at most 2), and a jump goes to `wild`, `prov`, `join`, `yes` or `no`
  (`F6Typing.jump_succ`), none of which has `entry`'s code. At the entry,
  `keysBelow_of_vpre` and `keysBelow_va` give keys below `lowBound + 13 < 2^20`.

Results: `runHypF6_g8phi2_of_state` (premise `G8phi2State`) and `runHypF6_g8phi2 : RunHypF6 phiP`,
with no premise.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG8phi2F6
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

def phiP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6-g8/g8_phi2.v.ast"
def phiV : VProg := vellvm_prog% "fixtures/f6-g8/g8_phi2.v.ast"
def phiM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6-g8/g8_phi2.ll"
theorem inF6_phi : Equiv.Fragment.InF6 phiP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_phi : lower phiP = phiV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "id")) (callee_attrs phiP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs phiP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs phiP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, phiP, phiV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

theorem corrP_phi : CorrP phiP phiM :=
  ⟨lower_phi ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end corpus

section facts
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (pId qId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

/-- `%r`. -/
abbrev rId : raw_id := Name (string% "r")
/-- `%c0`. -/
abbrev c0Id : raw_id := Name (string% "c0")
/-- `@id`. -/
abbrev idName : raw_id := Name (string% "id")

def idDf : definition dtyp (cfg dtyp) := phiV.m_definitions[0]!
def mainDf : definition dtyp (cfg dtyp) := phiV.m_definitions[1]!
def idB0 : block dtyp := (blks (df_instrs idDf))[0]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!
def wildB : block dtyp := (blks (df_instrs mainDf))[1]!
def provB : block dtyp := (blks (df_instrs mainDf))[2]!
def joinB : block dtyp := (blks (df_instrs mainDf))[3]!
def yesB : block dtyp := (blks (df_instrs mainDf))[4]!
def noB : block dtyp := (blks (df_instrs mainDf))[5]!

/-- The call of `@id` in `@main`'s `join` block. -/
abbrev callId (md : List (metadata dtyp)) : VInstrT :=
  ((IId rId, INSTR_Call (ptrT, EXP_Ident (ID_Global idName)) [((ptrT, locE qId), [])] [] []), md)

set_option maxRecDepth 10000 in
theorem phi_facts : phiV.m_definitions = [idDf, mainDf] ∧ phiV.m_globals = [] ∧
    phiV.m_declarations = [] ∧
    RM.find (init (df_instrs idDf)) (ocfg_map (blks (df_instrs idDf))) = some idB0 ∧
    RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    df_args mainDf = [] ∧ dc_name (df_prototype idDf) = idName ∧
    dc_name (df_prototype mainDf) = Name (string.ofString "main") ∧
    blks (df_instrs idDf) = [idB0] ∧ blks (df_instrs mainDf) = [mainB0, wildB, provB, joinB, yesB, noB] ∧
    idB0.blk_code = [] ∧ provB.blk_code = [] ∧ yesB.blk_code = [] ∧ noB.blk_code = [] ∧
    (∃ mdT, idB0.blk_term = ((IVoid 0, TERM_Ret (ptrT, locE pId)), mdT)) ∧
    (∃ m1 m2 m3 e0, mainB0.blk_code =
      [((IId aId, INSTR_Alloca i32 [al4]), m1),
       ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m2),
       ((IId c0Id, INSTR_Op (OP_ICmp false .Ne i64 (locE xId) e0)), m3)]) ∧
    (∃ mI, wildB.blk_code =
      [((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), mI)]) ∧
    ∃ mdC m5 m6, joinB.blk_code =
      [callId mdC,
       ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE rId) i64)), m5),
       ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m6)] :=
  ⟨by unfold idDf mainDf phiV; rfl, rfl, rfl, rfl, rfl, by unfold mainDf phiV; rfl,
    by unfold idDf phiV; rfl, by rw [Equiv.Sim.VMainF1.main_str]; unfold mainDf phiV; rfl,
    by unfold idB0 idDf phiV; rfl,
    by unfold mainB0 wildB provB joinB yesB noB mainDf phiV; rfl, rfl, rfl, rfl, rfl,
    ⟨_, rfl⟩, ⟨_, _, _, _, rfl⟩, ⟨_, rfl⟩, _, _, _, rfl⟩

theorem idName_ne_main : idName ≠ Name (string.ofString "main") := by decide +kernel

theorem hint_id : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "id") = none := by
  decide +kernel

theorem hni_id : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (.EXP_Ident (.ID_Global idName) : exp dtyp) = none := by decide +kernel

/-! ## g8_phi2 is a two-frame program -/

/-- The only call of `@main` names `@id`. -/
theorem main_call_id {i : VInstrT} {id : instr_id} {dt : dtyp} {n : raw_id}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    (hi : i = ((id, INSTR_Call (dt, EXP_Ident (ID_Global n)) args anns obs), md))
    (h : ∃ b ∈ blks (df_instrs mainDf), i ∈ b.blk_code) : n = idName := by
  obtain ⟨b, hb, hi'⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, -, hpc, hyc, hnc, -, ⟨m1, m2, m3, e0, hm⟩, ⟨mI, hw⟩,
    mdC, m5, m6, hj⟩ := phi_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hi
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hm] at hi'; simp at hi'
  · rw [hw] at hi'; simp at hi'
  · rw [hpc] at hi'; cases hi'
  · rw [hj] at hi'
    simp [callId] at hi'
    exact hi'.1.2.1.2
  · rw [hyc] at hi'; cases hi'
  · rw [hnc] at hi'; cases hi'

/-- `@id`'s code has no call (it has no instruction). -/
theorem id_noCall {i : VInstrT} (h : ∃ b ∈ blks (df_instrs idDf), i ∈ b.blk_code) : isCall i = false := by
  obtain ⟨b, hb, hi⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, hbl, -, hc, -⟩ := phi_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; rw [hc] at hi; cases hi

/-- **The closure hypotheses at g8_phi2**: `@main`'s frames call only `@id`, whose frames call
nothing. -/
theorem phi_hyp : TwoFrameHyp (lower phiP) (InDef mainDf) (InDef idDf) where
  mDrop _ _ _ h hc := h.drop hc
  mJump _ _ _ h _ hb := h.jump hb
  gDrop _ _ _ h hc := h.drop hc
  gJump _ _ _ h _ hb := h.jump hb
  call fr id dt dfg args anns obs md c b0 va hM hc hdm hb0 := by
    have hn := main_call_id rfl (inDef_mem hM hc)
    obtain ⟨hdefs, -⟩ := phi_facts
    rw [lower_phi, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl
    · exact InDef.entry hb0 va
    · obtain ⟨-, -, -, -, -, -, -, hmain, -⟩ := phi_facts
      exact absurd (hn ▸ hmain) idName_ne_main
  gNoCall fr i c hG hc hcall _ _ := by
    rw [id_noCall (inDef_mem hG hc)] at hcall; cases hcall

theorem phi_entry (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hdf : df ∈ (lower phiP).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    InDef mainDf (entryFrm df b0 va) := by
  obtain ⟨hdefs, -, -, -, -, -, hg, -⟩ := phi_facts
  rw [lower_phi, hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl
  · exact absurd (hg ▸ hn) idName_ne_main
  · exact InDef.entry hb va

/-- **Every reached position of g8_phi2 is a two-frame position**: `@main` alone, or `@id` called
from `join`'s call. -/
theorem phi_twoFrame {F : FTab} {x : VPos} (h : Reach6 phiP F x) :
    TwoFrameInv (InDef mainDf) (InDef idDf) x :=
  twoFrame_reach phi_hyp phi_entry h

/-- **The code shape of an `@main` frame**: empty, or a suffix of `entry`, `wild` or `join`. -/
theorem main_shape {fr : VFrm} (hM : InDef mainDf fr) :
    fr.code = [] ∨ (∃ k, fr.code = mainB0.blk_code.drop k) ∨ (∃ k, fr.code = wildB.blk_code.drop k) ∨
      ∃ k, fr.code = joinB.blk_code.drop k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, -, hpc, hyc, hnc, -⟩ := phi_facts
  obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl ⟨k, hk⟩)
  · exact .inr (.inr (.inl ⟨k, hk⟩))
  · exact .inl (by rw [hk, hpc, List.drop_nil])
  · exact .inr (.inr (.inr ⟨k, hk⟩))
  · exact .inl (by rw [hk, hyc, List.drop_nil])
  · exact .inl (by rw [hk, hnc, List.drop_nil])

/-- An `@id` frame has empty code. -/
theorem id_code {fr : VFrm} (hG : InDef idDf fr) : fr.code = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, hgb, -, hc, -⟩ := phi_facts
  obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
  rw [hgb] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  rw [hk, hc, List.drop_nil]

/-- **The code shape at g8_phi2**: every reached top frame runs a suffix of `@main`'s `entry`,
`wild` or `join` code, or empty code. -/
def G8phi2Shape (x : VPos) : Prop :=
  x.top.code = [] ∨ (∃ k, x.top.code = mainB0.blk_code.drop k) ∨
    (∃ k, x.top.code = wildB.blk_code.drop k) ∨ ∃ k, x.top.code = joinB.blk_code.drop k

theorem phi_shape {F : FTab} {x : VPos} (h : Reach6 phiP F x) : G8phi2Shape x := by
  rcases phi_twoFrame h with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
  · exact main_shape hM
  · exact .inl (id_code hG)

end facts

/-! ## The head instructions and the syntactic clauses -/

section clauses
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (pId qId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)

set_option maxRecDepth 10000 in
/-- **The eight head shapes of a `G8phi2Shape` position**: empty code; `entry`'s `alloca` (the
whole `entry` code), `%x = ptrtoint`, `%c0 = icmp ne`; `wild`'s `inttoptr`; `join`'s call of `@id`
(the whole `join` code), `%y = ptrtoint`, `%c = icmp eq`. -/
theorem phi_heads {x : VPos} (h : G8phi2Shape x) :
    x.top.code = [] ∨
    (∃ m c, x.top.code = ((IId aId, INSTR_Alloca i32 [al4]), m) :: c ∧ x.top.code = mainB0.blk_code) ∨
    (∃ m c, x.top.code =
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m) :: c) ∨
    (∃ m e0 c, x.top.code = ((IId c0Id, INSTR_Op (OP_ICmp false .Ne i64 (locE xId) e0)), m) :: c) ∨
    (∃ m c, x.top.code =
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m) :: c) ∨
    (∃ md c, x.top.code = callId md :: c ∧ x.top.code = joinB.blk_code) ∨
    (∃ m c, x.top.code =
      ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE rId) i64)), m) :: c) ∨
    (∃ m c, x.top.code = ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m) :: c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨m1, m2, m3, e0, hm⟩, ⟨mI, hw⟩,
    mdC, m5, m6, hj⟩ := phi_facts
  rcases h with h0 | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl h0
  · have hk' := hk
    rw [hm] at hk
    rcases k with _ | _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inl ⟨_, _, hk, by simpa using hk'⟩)
    · exact .inr (.inr (.inl ⟨_, _, hk⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, _, hk⟩)))
    · exact .inl (by rw [hk]; simp)
  · rw [hw] at hk
    rcases k with _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))
    · exact .inl (by rw [hk]; simp)
  · have hk' := hk
    rw [hj] at hk
    rcases k with _ | _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk, by simpa using hk'⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, hk⟩))))))
    · exact .inl (by rw [hk]; simp)

/-- The call of `@id` is not `malloc`. -/
theorem headMalloc_callId {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callId md :: c) : GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc; rw [h]
  simp [GlueF4.isMallocExp, hni_id]

/-- The call of `@id` is not `free`. -/
theorem headFree_callId {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callId md :: c) : GlueF4.headFree x = none := by
  unfold GlueF4.headFree; rw [h]
  simp [GlueF4.isFreeExp, hni_id]

/-- The call of `@id` is not a memory intrinsic. -/
theorem headMemIntr_callId {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callId md :: c) : GlueF4.headMemIntr x = none := by
  unfold GlueF4.headMemIntr; rw [h]
  simp [Equiv.Corr.memIntr?, hint_id]

set_option maxRecDepth 10000 in
/-- **g8_phi2 accesses nothing**: no `load`, `store` or memory intrinsic at any head. -/
theorem accessOps_phi {x : VPos} (h : G8phi2Shape x) : headAccessOps x = [] := by
  rcases phi_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · have hi := headMemIntr_callId h
    unfold headAccessOps headAccess; rw [hi, h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl

/-- **NoWildAccess, per position**: nothing is accessed. -/
theorem not_badWild_phi {F : FTab} {x : VPos} (h : G8phi2Shape x) : ¬ BadWild F x := by
  rintro ⟨o, a, ho, -⟩
  rw [accessOps_phi h] at ho
  exact List.not_mem_nil ho

/-- **NoDanglingObs, per position**: nothing is accessed. -/
theorem not_badDangling_phi {F : FTab} {x : VPos} (h : G8phi2Shape x) : ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid, ho, -⟩
  rw [accessOps_phi h] at ho
  exact List.not_mem_nil ho

set_option maxRecDepth 10000 in
/-- **StoreInRange, per position**: no `store`, and both `ptrtoint`s are to `i64`. -/
theorem storeInRange_phi {F : FTab} {x : VPos} (h : G8phi2Shape x) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a, hc, -⟩
    rcases phi_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
      (rw [h] at hc; simp at hc)
  · rintro ⟨id, t, e, sz, md, c', a, hc, hsz, -⟩
    rcases phi_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
      rw [h] at hc
    all_goals first
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hc; done)
      | (simp at hc; done)
      | skip
    all_goals
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Op.injEq, exp.OP_Conversion.injEq,
        dtyp.DTYPE_Base.injEq, dtyp_base.DTYPE_I.injEq] at hc
      obtain ⟨⟨⟨-, -, -, -, rfl⟩, -⟩, -⟩ := hc
      revert hsz; decide

set_option maxRecDepth 10000 in
/-- **NoPtrMix, per position**: no `load`. -/
theorem not_badPtrMix_phi {F : FTab} {x : VPos} (h : G8phi2Shape x) : ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, -⟩
  rcases phi_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (rw [h] at hc; simp at hc)

set_option maxRecDepth 10000 in
/-- **NoInboundsWild (clause 7), per position**: no `getelementptr`. -/
theorem not_badInboundsWild_phi {F : FTab} {x : VPos} (h : G8phi2Shape x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, hc, -⟩
  rcases phi_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (rw [h] at hc; simp at hc)

set_option maxRecDepth 100000 in
theorem modF4_phi : Equiv.Ops.MemInvInitF4.ModF4 (lower phiP) phiM where
  globals := by rw [lower_phi]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_phi]; decide +kernel
  nodup := by rw [lower_phi]; decide +kernel
  noKernel := by decide +kernel

/-- `phiP`'s `lowBound` is small. -/
theorem lowBound_phi : Equiv.Ops.MemInvInitF4.lowBound (lower phiP) < 100 := by
  rw [lower_phi]; decide +kernel

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca` arm, per position**: at `entry`'s `alloca`, keys below `B` with
`1 ≤ B < 2^40` give LLVM2Lean's acceptance of Vellvm's next address; the call of `@id` is not
`malloc`. -/
theorem notBadPlace_phi {F : FTab} {x : VPos} (h : G8phi2Shape x)
    (hK : x.top.code = mainB0.blk_code →
      ∃ B, 1 ≤ B ∧ B < 2 ^ 40 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) :
    ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c', n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rcases phi_heads h with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    obtain ⟨B, hB1, hB2, hKB⟩ := hK hk
    rw [h] at hc
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hc
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hc
    have hn1 : n = 1 := hn
    subst hn1
    have e1 : allocaAlignL i32 [al4] = some 4 := by decide +kernel
    rw [e1] at hal; cases hal
    have e2 : Equiv.Bridge.toTy? i32 = some (.int 32) := rfl
    rw [e2] at htl; cases htl
    have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    rw [e3] at hbad
    rcases hbad with h | h
    · exact h (by decide +kernel)
    · exact h (F6RunHypInstClauses.placeOk_next 4 (.inl rfl) hB1 hB2 hKB _ (by decide))
  · rcases phi_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
    all_goals first
      | (rw [headMalloc_callId h] at hm; cases hm)
      | (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 100000 in
/-- **NoUnnamedAddrObs for `g8_phi2.ll`**: no `unnamed_addr` global or definition. -/
theorem noUnnamedAddrObs_phi : NoUnnamedAddrObs phiP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_phi]; decide +kernel)
    (by rw [lower_phi]; decide +kernel)

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `g8_phi2.ll`** (no run invariant needed): no global,
and the addresses of `@id` and `@main` are below `lowBound`. As `RunHypG8retF6.notBadPlaceInit_g8`. -/
theorem notBadPlaceInit_phi (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower phiP) F s0 a) : ¬ BadPlaceInit (lower phiP) s0 := by
  obtain ⟨hdf, hgl, -, -, -, -, -, hnM, -⟩ := phi_facts
  have hba : mcfg_block_addresses (lower phiP) = [] := by rw [lower_phi]; decide +kernel
  have hni : ∀ d ∈ (lower phiP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_phi]; decide +kernel
  have hdecl : (lower phiP).m_declarations = [] := by rw [lower_phi]; decide +kernel
  have hglob : (lower phiP).m_globals = [] := by rw [lower_phi, hgl]
  have hdefs : (lower phiP).m_definitions = [idDf, mainDf] := by rw [lower_phi, hdf]
  have hE :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [phiP] []) (lower phiP)
      mainDf rfl hba modF4_phi.nodup hni (by rw [hglob]; decide) (by rw [hglob]; decide)
      Equiv.Ops.GInitF4.iniOf (Equiv.Ops.GInitF4.ginit_iniOf modF4_phi.globals modF4_phi.ok)
      (by rw [hdefs]; simp) hnM
  obtain ⟨F1, fv1, s1, -, -, -, -, -, hV, -, -, -, -, -, -, hA, -⟩ := hE
  obtain rfl := GlueF4.vpre_det hV hP.1
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_phi hba hV
  have hlb := lowBound_phi
  rintro (⟨pre, g, post, -, -, -, -, hg, -⟩ | ⟨f, fv, c, aid, hf, hl, hp, hbad⟩)
  · rw [hglob] at hg; simp at hg
  · rw [hdecl] at hf
    simp only [List.map_nil, List.not_mem_nil, or_false, List.mem_map] at hf
    obtain ⟨d, hd, rfl⟩ := hf
    have hm : (dc_name (df_prototype d), DTYPE_Base DTYPE_Pointer) ∈
        Equiv.Ops.MainEntryF4.declTab ((lower phiP).m_declarations ++
          (lower phiP).m_definitions.map df_prototype) ++
        Equiv.Ops.MainEntryF4.globTab (lower phiP).m_globals := by
      have hi := hni d hd
      rw [hdecl, hglob]
      simp only [Equiv.Ops.MainEntryF4.declTab, Equiv.Ops.MainEntryF4.globTab, List.nil_append,
        List.map_nil, List.append_nil]
      exact List.mem_map.2 ⟨df_prototype d, List.mem_filter.2 ⟨List.mem_map_of_mem hd, by simp [hi]⟩, rfl⟩
    obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hA.2.2.1 _ hm
    rw [hl'] at hl
    cases hl
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨mb, hmb⟩ := how 0 (by
      show 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat
      decide +kernel)
    have hlt := (hK _ _ hmb).2
    simp only [Z.toInt_ofInt] at hlt
    have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
    rcases hbad with h | h
    · unfold argvLow at h; omega
    · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; omega⟩

/-! ## F4's clauses (`RunHypF4At`), per position -/

/-- **The state fact at a position of g8_phi2**: at `entry`'s `alloca` (code `mainB0.blk_code`),
Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20`. -/
def G8phi2State (x : VPos) : Prop :=
  x.top.code = mainB0.blk_code →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B

set_option maxRecDepth 10000 in
/-- **F4's clause 1 (`RunHypF3.Bad` over `withLogG`), per position**: no access and no
`getelementptr`; the `alloca` of 4 bytes is within the budget. -/
theorem not_bad_phi {F : FTab} {x : VPos} (hS : G8phi2Shape x) (hK : G8phi2State x) :
    ¬ Bad F (GlueF4.withLogG (lower phiP) x) := by
  have hy : (GlueF4.withLogG (lower phiP) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower phiP) x).st = x.st := rfl
  generalize GlueF4.withLogG (lower phiP) x = y at hy hys ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  have hop : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → headAccess y = none →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hA hg hal => F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hc hg) (not_badAlign_of_none hA) (not_badBound_of_head hc hal)
  rcases phi_heads hS with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    rw [← hyc] at h
  · exact F6RunHypInstF4.not_bad_nil h
  · -- `%a = alloca i32, align 4`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (hyc ▸ hk)
    have hA := headAccess_none_of_alloca h
    refine F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head h (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
    rintro ⟨id, t, anns, md, c', n, h', hn, hno⟩
    rw [h] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    exact hno (RunHypG8retF6.allocOk_g8 hB1 hB2 hKB 4 4 (.inl rfl) (by decide))
  all_goals
    exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)

/-- **F4's clause 2 (`BadConstWrite`)**: no global. -/
theorem not_badConstWrite_phi (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower phiP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [lower_phi, phi_facts.2.1] at hg
  simp at hg

set_option maxRecDepth 10000 in
/-- **F4's clause 3 (`BadBoundMalloc`)**: the only call is of `@id`, which is not `malloc`. -/
theorem not_badBoundMalloc_phi {F : FTab} {x : VPos} (hS : G8phi2Shape x) : ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hm, -⟩
  rcases phi_heads hS with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  all_goals first
    | (rw [headMalloc_callId h] at hm; cases hm)
    | (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 100000 in
/-- **F4's clause 4 (`BadPutsByte`)**: the only call names the definition `@id`
(`ExamplesRunF5Call.putsDefined_of_defCalls`). The argument `%q` is a pointer, so the `i64`
argument route of `RunHypG8retF6.not_badPutsByte_g8` does not apply here. -/
theorem putsDefined_phi : GlueF4.PutsDefined phiP :=
  ExamplesRunF5Call.putsDefined_of_defCalls (by rw [lower_phi]; decide +kernel)

set_option maxRecDepth 10000 in
/-- **F4's clause 5 (`BadIntrAccess`)**: the only call is of `@id`, not a memory intrinsic. -/
theorem not_badIntrAccess_phi {F : FTab} {x : VPos} (hS : G8phi2Shape x) :
    ¬ GlueF4.BadIntrAccess (lower phiP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  rcases phi_heads hS with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  all_goals first
    | (rw [headMemIntr_callId h] at hm; cases hm)
    | (unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 10000 in
/-- **F4's clause 6 (`BadFree`)**: the only call is of `@id`, not `free`. -/
theorem not_badFree_phi {F : FTab} {x : VPos} (hS : G8phi2Shape x) : ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hm, -⟩
  rcases phi_heads hS with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, e0, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  all_goals first
    | (rw [headFree_callId h] at hm; cases hm)
    | (unfold GlueF4.headFree at hm; rw [h] at hm; cases hm)

/-! ## Assembly -/

/-- **`RunHypF4At (Reach6 phiP)` from `G8phi2State`** at every reached position: F4's six clauses. -/
theorem runHypF4At_phi_of (hI : ∀ F x, Reach6 phiP F x → G8phi2State x) :
    FnF4.RunHypF4At (Equiv.Corr.lower phiP) (Reach6 phiP) :=
  ⟨fun F x hR => not_bad_phi (phi_shape hR) (hI F x hR), fun F x _ => not_badConstWrite_phi F x,
    fun _ _ hR => not_badBoundMalloc_phi (phi_shape hR),
    fun F x hR => putsDefined_phi F x (F6.reach4_of_reach6 hR),
    fun _ _ hR => not_badIntrAccess_phi (phi_shape hR), fun _ _ hR => not_badFree_phi (phi_shape hR)⟩

/-- **`RunHypF6 phiP` from the state fact**: all eight conjuncts (F4's part, F6's six clauses and
clause 7, `NoInboundsWild`). The shape is `phi_shape` (`twoFrame_reach`). -/
theorem runHypF6_g8phi2_of_state (hI : ∀ F x, Reach6 phiP F x → G8phi2State x) : RunHypF6 phiP :=
  ⟨runHypF4At_phi_of hI,
    ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_phi F s0 a hP,
      fun F x hR => notBadPlace_phi (phi_shape hR)
        (fun hk => let ⟨B, h1, h2, h3⟩ := hI F x hR hk; ⟨B, h1, by omega, h3⟩)⟩,
    fun _ _ hR => storeInRange_phi (phi_shape hR),
    fun _ _ hR => not_badWild_phi (phi_shape hR),
    noUnnamedAddrObs_phi,
    fun _ _ hR => not_badDangling_phi (phi_shape hR),
    fun _ _ hR => not_badPtrMix_phi (phi_shape hR),
    fun _ _ hR => not_badInboundsWild_phi (phi_shape hR)⟩

end clauses

/-! ## `G8phi2State` at every reached position -/

section state
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (pId qId)

set_option maxRecDepth 10000 in
theorem main_len : mainB0.blk_code.length = 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨m1, m2, m3, e0, hm⟩, -⟩ := phi_facts
  rw [hm]; rfl

set_option maxRecDepth 10000 in
/-- Every `@main` frame's code has length at most 3 (`entry` and `join` have 3 instructions,
`wild` has 1). -/
theorem main_len_le {fr : VFrm} (hM : InDef mainDf fr) : fr.code.length ≤ 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨m1, m2, m3, e0, hm⟩, ⟨mI, hw⟩,
    mdC, m5, m6, hj⟩ := phi_facts
  rcases main_shape hM with h | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
  · simp
  · rw [List.length_drop, hm]; simp
  · rw [List.length_drop, hw]; simp; omega
  · rw [List.length_drop, hj]; simp

/-- Every code of a reached position has length at most 3. -/
theorem reach_len_le {F : FTab} {x : VPos} (h : Reach6 phiP F x) : x.top.code.length ≤ 3 := by
  rcases phi_twoFrame h with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
  · exact main_len_le hM
  · rw [id_code hG]; simp

set_option maxRecDepth 100000 in
/-- **No jump of `@main` targets `entry`**, and every terminator of `@main` is well-typed for
`F6Typing.jump_succ`. -/
theorem main_succs : ∀ b ∈ blks (df_instrs mainDf),
    Equiv.Corr.termOkD5 [] b.blk_term.1.2 = true ∧
      mainB0.blk_id ∉ Equiv.Corr.termSuccs b.blk_term.1.2 := by
  unfold mainB0 mainDf phiV; decide +kernel

set_option maxRecDepth 10000 in
/-- **No step of g8_phi2 lands on `entry`'s code.** An instruction or library step shortens a code
of length at most 3; a call enters `@id` (empty code); a return resumes `join` after its call (a
code of length at most 2); a jump of `@main` never targets `entry` (`main_succs`), and the other
blocks with code of length 3 (`join`) start with a call; `@id` has no instruction. -/
theorem not_step_into_entry {F : FTab} {x y : VPos} (hx : Reach6 phiP F x)
    (h : VStep6 (lower phiP) F x y) (hy : y.top.code = mainB0.blk_code) : False := by
  have hRy : Reach6 phiP F y := Equiv.Whole.F6Mutations.Reach6.steps hx (.step h (.refl _))
  have hlen := reach_len_le hx
  have hyl : y.top.code.length = 3 := by rw [hy, main_len]
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hgc, hpc, hyc, hnc, -, ⟨m1, m2, m3, e0, hm⟩, ⟨mI, hw⟩,
    mdC, m5, m6, hj⟩ := phi_facts
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, -⟩ | ⟨hl, -⟩
  · cases hv with
    | instr fr i c cs s s' log log' hc _ _ _ =>
      have : (i :: c).length ≤ 3 := hc ▸ hlen
      have hcl : c.length = 3 := hyl
      simp at this; omega
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi =>
      rcases phi_twoFrame hRy with ⟨hcs, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · cases hcs
      · rw [id_code hG] at hyl; cases hyl
    | jump fr cs s s' s'' log tgt b hc ht hb _ =>
      have hcode : b.blk_code = mainB0.blk_code := hy
      rcases phi_twoFrame hx with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · obtain ⟨hmap, b', hb', -, hterm⟩ := hM
        change RM.find tgt fr.bmap = some b at hb
        rw [hmap] at hb
        have hbm := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
        rw [Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
        have hid := (F6Typing.findBlock_spec hb).2
        obtain ⟨hok, hnot⟩ := main_succs b' hb'
        have hsucc := F6Typing.jump_succ (gl := []) (by have e : fr.term = b'.blk_term := hterm; rw [e]; exact hok) ht
        have e : fr.term = b'.blk_term := hterm
        rw [e] at hsucc
        rw [hbl] at hbm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
        rcases hbm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnot (hid ▸ hsucc)
        · rw [hw, hm] at hcode; simp at hcode
        · rw [hpc, hm] at hcode; simp at hcode
        · rw [hj, hm] at hcode; simp [callId] at hcode
        · rw [hyc, hm] at hcode; simp at hcode
        · rw [hnc, hm] at hcode; simp at hcode
      · obtain ⟨hmap, -⟩ := hG
        change RM.find tgt fr.bmap = some b at hb
        rw [hmap] at hb
        have hbm := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
        rw [hgb] at hbm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
        subst hbm
        rw [hgc, hm] at hcode; simp at hcode
    | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
      rcases phi_twoFrame hx with ⟨hcs, -⟩ | ⟨cl, fr0, id, dt, f, args, anns, obs, md, hcs, hM0, h0, -⟩
      · cases hcs
      · simp only [List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        have h3 := main_len_le hM0
        rw [h0, List.length_cons] at h3
        have : c.frm.code.length = 3 := hyl
        omega
  · cases hl with
    | intr fr i c cs s s' log log' n hc _ _ _ =>
      have : (i :: c).length ≤ 3 := hc ▸ hlen
      have hcl : c.length = 3 := hyl
      simp at this; omega
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ _ _ _ =>
      have : (i :: c).length ≤ 3 := hc ▸ hlen
      have hcl : c.length = 3 := hyl
      simp at this; omega

theorem state_steps {F : FTab} {x y : VPos} (hx : Reach6 phiP F x) (hI : G8phi2State x)
    (h : VSteps6 (lower phiP) F x y) : G8phi2State y := by
  induction h with
  | refl => exact hI
  | step h1 _ ih =>
    exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _)))
      (fun hy => (not_step_into_entry hx h1 hy).elim)

set_option maxRecDepth 100000 in
/-- **Every reached position of g8_phi2 satisfies `G8phi2State`.** At `@main`'s entry, Vellvm's
keys are below `lowBound + 13 < 2^20` (`keysBelow_of_vpre`, then the varargs block,
`keysBelow_va`); after it, no step lands on `entry`'s code again (`not_step_into_entry`). -/
theorem reach_g8phi2State {F : FTab} {x : VPos} (h : Reach6 phiP F x) : G8phi2State x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 phiP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine state_steps hR0 ?_ hs
  obtain ⟨hdf, -, -, -, hfM, hargs, hnG, -⟩ := phi_facts
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_phi, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl
  · exact absurd (hnG ▸ hn) idName_ne_main
  rw [hfM] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args mainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hba : mcfg_block_addresses (lower phiP) = [] := by rw [lower_phi]; decide +kernel
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_phi hba hV
  have hlb := lowBound_phi
  have hK' := Equiv.Whole.F6Mutations.keysBelow_va
    (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS
  exact fun _ => ⟨_, by omega, by omega, hK'⟩

/-- **`RunHypF6` for `g8_phi2.ll`**, with no premise. -/
theorem runHypF6_g8phi2 : RunHypF6 phiP :=
  runHypF6_g8phi2_of_state fun _ _ h => reach_g8phi2State h

end state

end Equiv.Whole.RunHypG8phi2F6
