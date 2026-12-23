import Equiv.Whole.RunHypG8csF6
import Equiv.Whole.EntryF6VEntry
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `RunHypF6` for `g8_callee_global.ll` from per-position facts

`g8_callee_global.ll` (`fixtures/f6-g8/`, `cgP`, byte-identical to main's recorded
probe) has one global, `@gp = global ptr null` (no `align`), and two frames. `@main` runs
`%a = alloca i32`, `%x = ptrtoint ptr %a to i64`, `call void @put(i64 %x)`, `%q = load ptr, ptr @gp`,
`%y = ptrtoint ptr %q to i64`, `%c = icmp eq i64 %y, %x`, and branches to two `ret` blocks. `@put`
runs `%p = inttoptr i64 %x to ptr` and `store ptr %p, ptr @gp`. So the callee stores a wildcard
pointer into global memory, and the caller reloads it. The stacked sibling of
`RunHypG8csF6` (`g8_callee_store.ll`), with the same split.

This file reduces every clause of `RunHypF6 cgP` (F4's six clauses, F6's six clauses and clause 7,
`NoInboundsWild`) to a per-position fact `G8cgFacts := G8cgShape ∧ G8cgState`.

* `G8cgShape x`: the top frame's code is empty, a suffix of `@main`'s entry block, or a suffix of
  `@put`'s block. `cg_shape` (through `ReachTwoFrameF6.twoFrame_reach`, with `cg_hyp`) discharges
  it at every `Reach6 cgP` position.
* `G8cgState x`, the state facts the clauses read, kept as a premise:
  * at `@main`'s `alloca`, Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20`
    (AddrAdmissible's `alloca` arm and F4's `BadBound`);
  * at `@main`'s call of `@put`, `%x` is an `i64` (`BadPutsByte`: the only argument is not a
    pointer);
  * at `@put`'s `store`, `%p` is a pointer whose address is in `[0, 2^64)` (`StoreInRange`);
  * at `@put`'s `store` and `@main`'s `load`, `@gp` is `SlotG`: the global environment binds it to an
    allocation pointer of a live id whose entry in the log with globals (`GlueF4.logG`) is `@gp`'s
    own 8-byte `ptr` entry, inside `[0, 2^64)` (`BadAccess`/`BadAlign` over `withLogG`,
    `NoWildAccess`, `NoDanglingObs`);
  * at `@main`'s `load`, `@gp`'s 8 bytes are one pointer's bytes in order (`NoPtrMix`).

  None of these facts is false on the probe's run: `@gp`'s slot is the global's own live
  allocation in both frames, and the wildcard pointer `%p` is only stored and reloaded, never used
  as an access base.

Clauses with no state premise: the call of `@put` is neither `malloc` nor `free` nor a memory
intrinsic (`hni_put`); `@gp` is not `constant` (`not_badConstWrite_cg`); there is no
`getelementptr`. **AddrAdmissible's initialisation arm** (`notBadPlaceInit_cg`) is proved, global
arm included, from `@main`'s F6 entry (`EntryF6VEntry.interpreter_main_entry_runs6` with
`EntryF6PtrInit.globInitPtr6_of_F6`): `@gp`'s table entry gives a positive address aligned to 8
owning 8 bytes below `lowBound < 100` (`EntryF6VEntryPin.entryPin4_F6`'s keys), so `allocSize`
equals Vellvm's store size, the global ends below `argvLow`, and LLVM2Lean's `Static` placement at
`globalAlignL = 8` holds. No named premise is left for it.

Results: `cg_heads`, the per-clause lemmas, `runHypF4At_g8cg_of`,
`runHypF6_g8cg_of : (∀ F x, Reach6 cgP F x → G8cgFacts x) → RunHypF6 cgP` and
`runHypF6_g8cg_of_state`, whose only premise is `G8cgState`.

Scope: the LLVM2Lean side does not appear here (`RunHypF6` is a Vellvm-side hypothesis), and
`G8cgState` is a premise, not proved from a run invariant.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG8cgF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypG8csF6 (putName putName_ne_main hint_put evalTo_local allocOk_cs)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I

def cgP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6-g8/g8_callee_global.v.ast"
def cgV : VProg := vellvm_prog% "fixtures/f6-g8/g8_callee_global.v.ast"
def cgM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6-g8/g8_callee_global.ll"
theorem inF6_cg : Equiv.Fragment.InF6 cgP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_cg : lower cgP = cgV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "put")) (callee_attrs cgP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs cgP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs cgP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, cgP, cgV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

theorem corrP_cg : CorrP cgP cgM :=
  ⟨lower_cg ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

section facts
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

/-- `@gp`. -/
abbrev gpId : raw_id := Name (string% "gp")
/-- The operand `@gp`. -/
abbrev gpE : exp dtyp := EXP_Ident (ID_Global gpId)

def cgPutDf : definition dtyp (cfg dtyp) := cgV.m_definitions[0]!
def cgMainDf : definition dtyp (cfg dtyp) := cgV.m_definitions[1]!
def cgPutB0 : block dtyp := (blks (df_instrs cgPutDf))[0]!
def cgMainB0 : block dtyp := (blks (df_instrs cgMainDf))[0]!
def cgYesB : block dtyp := (blks (df_instrs cgMainDf))[1]!
def cgNoB : block dtyp := (blks (df_instrs cgMainDf))[2]!
def cgGp : global dtyp := cgV.m_globals[0]!

/-- The call of `@put` in `@main`. -/
abbrev callPut1 (md : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global putName))
    [((i64, locE xId), [])] [] []), md)

set_option maxRecDepth 10000 in
theorem cg_facts : cgV.m_definitions = [cgPutDf, cgMainDf] ∧ cgV.m_globals = [cgGp] ∧
    cgV.m_declarations = [] ∧
    RM.find (init (df_instrs cgPutDf)) (ocfg_map (blks (df_instrs cgPutDf))) = some cgPutB0 ∧
    RM.find (init (df_instrs cgMainDf)) (ocfg_map (blks (df_instrs cgMainDf))) = some cgMainB0 ∧
    df_args cgMainDf = [] ∧ dc_name (df_prototype cgPutDf) = putName ∧
    dc_name (df_prototype cgMainDf) = Name (string.ofString "main") ∧
    blks (df_instrs cgPutDf) = [cgPutB0] ∧ blks (df_instrs cgMainDf) = [cgMainB0, cgYesB, cgNoB] ∧
    cgYesB.blk_code = [] ∧ cgNoB.blk_code = [] ∧
    (∃ mdI mdS, cgPutB0.blk_code =
      [((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), mdI),
       ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, gpE) [al8]), mdS)]) ∧
    ∃ m1 m2 mdC m4 m5 m6, cgMainB0.blk_code =
      [((IId aId, INSTR_Alloca i32 [al4]), m1),
       ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m2),
       callPut1 mdC,
       ((IId qId, INSTR_Load ptrT (ptrT, gpE) [al8]), m4),
       ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m5),
       ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m6)] :=
  ⟨by unfold cgPutDf cgMainDf cgV; rfl, by unfold cgGp cgV; rfl, rfl, rfl, rfl, by unfold cgMainDf cgV; rfl,
    by unfold cgPutDf cgV; rfl, by rw [Equiv.Sim.VMainF1.main_str]; unfold cgMainDf cgV; rfl,
    by unfold cgPutB0 cgPutDf cgV; rfl, by unfold cgMainB0 cgYesB cgNoB cgMainDf cgV; rfl, rfl, rfl,
    ⟨_, _, rfl⟩, _, _, _, _, _, _, rfl⟩

/-- `@gp`'s global record: `ptr`, not `constant`, not an alias, no `align`, no `unnamed_addr`. -/
theorem cgGp_facts : cgGp.g_ident = gpId ∧ cgGp.g_typ = ptrT ∧ cgGp.g_constant = false ∧
    cgGp.g_alias = false ∧ g_align cgGp = none ∧ (g_unnamed_addr cgGp).isSome = false := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide +kernel

/-! ## g8_callee_global is a two-frame program -/

/-- The only call of `@main` names `@put`. -/
theorem main_call_put {i : VInstrT} {id : instr_id} {dt : dtyp} {n : raw_id}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    (hi : i = ((id, INSTR_Call (dt, EXP_Ident (ID_Global n)) args anns obs), md))
    (h : ∃ b ∈ blks (df_instrs cgMainDf), i ∈ b.blk_code) : n = putName := by
  obtain ⟨b, hb, hi'⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, hy, hn, -, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · rw [hm] at hi'; subst hi
    simp [callPut1] at hi'
    exact hi'.1.2.1.2
  · rw [hy] at hi'; cases hi'
  · rw [hn] at hi'; cases hi'

/-- `@put`'s code has no call. -/
theorem put_noCall {i : VInstrT} (h : ∃ b ∈ blks (df_instrs cgPutDf), i ∈ b.blk_code) : isCall i = false := by
  obtain ⟨b, hb, hi⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, hbl, -, -, -, ⟨mdI, mdS, hg⟩, -⟩ := cg_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; rw [hg] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl

/-- **The closure hypotheses at g8_callee_global**: `@main`'s frames call only `@put`, whose
frames call nothing. -/
theorem cg_hyp : TwoFrameHyp (lower cgP) (InDef cgMainDf) (InDef cgPutDf) where
  mDrop _ _ _ h hc := h.drop hc
  mJump _ _ _ h _ hb := h.jump hb
  gDrop _ _ _ h hc := h.drop hc
  gJump _ _ _ h _ hb := h.jump hb
  call fr id dt dfg args anns obs md c b0 va hM hc hdm hb0 := by
    have hn := main_call_put rfl (inDef_mem hM hc)
    obtain ⟨hdefs, -⟩ := cg_facts
    rw [lower_cg, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl
    · exact InDef.entry hb0 va
    · obtain ⟨-, -, -, -, -, -, -, hmain, -⟩ := cg_facts
      exact absurd (hn ▸ hmain) putName_ne_main
  gNoCall fr i c hG hc hcall _ _ := by
    rw [put_noCall (inDef_mem hG hc)] at hcall; cases hcall

theorem cg_entry (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hdf : df ∈ (lower cgP).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    InDef cgMainDf (entryFrm df b0 va) := by
  obtain ⟨hdefs, -, -, -, -, -, hg, -⟩ := cg_facts
  rw [lower_cg, hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl
  · exact absurd (hg ▸ hn) putName_ne_main
  · exact InDef.entry hb va

/-- **Every reached position of g8_callee_global is a two-frame position.** -/
theorem cg_twoFrame {F : FTab} {x : VPos} (h : Reach6 cgP F x) :
    TwoFrameInv (InDef cgMainDf) (InDef cgPutDf) x :=
  twoFrame_reach cg_hyp cg_entry h

/-- **The code shape at g8_callee_global**: a suffix of `@main`'s entry block or of `@put`'s
block, or a terminator. -/
theorem cg_shape {F : FTab} {x : VPos} (h : Reach6 cgP F x) :
    x.top.code = [] ∨ (∃ k, x.top.code = cgMainB0.blk_code.drop k) ∨
      ∃ k, x.top.code = cgPutB0.blk_code.drop k := by
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hy, hn, -⟩ := cg_facts
  have htop : InDef cgMainDf x.top ∨ InDef cgPutDf x.top := by
    rcases cg_twoFrame h with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
    · exact .inl hM
    · exact .inr hG
  rcases htop with hM | hG
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
    rw [hbl] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact .inr (.inl ⟨k, hk⟩)
    · exact .inl (by rw [hk, hy, List.drop_nil])
    · exact .inl (by rw [hk, hn, List.drop_nil])
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
    rw [hgb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact .inr (.inr ⟨k, hk⟩)

end facts

/-! ## The per-position facts -/

section clauses
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)

/-- **The code shape at a position of g8_callee_global** (discharged by `cg_shape`). -/
def G8cgShape (x : VPos) : Prop :=
  x.top.code = [] ∨ (∃ k, x.top.code = cgMainB0.blk_code.drop k) ∨ ∃ k, x.top.code = cgPutB0.blk_code.drop k

/-- `@gp`'s slot: the global environment binds `@gp` to a pointer `(ag, some [aid])` of a live id,
whose entry in the log with globals (`GlueF4.logG`) is `@gp`'s own 8-byte `ptr` entry, inside
`[0, 2^64)`. -/
def SlotG (x : VPos) : Prop :=
  ∃ ag aid, Maps.lookup gpId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))) ∧
    VLiveAid x.st.1 aid ∧
    GlueF4.logG (lower cgP) x aid = some ⟨ag, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT,
      declAlign ptrT []⟩ ∧
    0 ≤ ag.toInt ∧ ag.toInt + 8 ≤ 2 ^ 64

/-- **The state facts at a position of g8_callee_global**:
* at `@main`'s `alloca`, Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20`;
* at `@main`'s call of `@put` (`cgMainB0.blk_code.drop 2`), `%x` is an `i64`;
* at `@put`'s `store` (`cgPutB0.blk_code.drop 1`), `%p` is a pointer with address in `[0, 2^64)`;
* at `@put`'s `store` and at `@main`'s `load` (`cgMainB0.blk_code.drop 3`), `@gp` is `SlotG`;
* at `@main`'s `load`, `@gp`'s 8 bytes are one pointer's bytes in order. -/
def G8cgState (x : VPos) : Prop :=
  (x.top.code = cgMainB0.blk_code →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (x.top.code = cgMainB0.blk_code.drop 2 →
    ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i))) ∧
  (x.top.code = cgPutB0.blk_code.drop 1 →
    ∃ A pr, Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, pr))) ∧
      0 ≤ A.toInt ∧ A.toInt < 2 ^ 64) ∧
  (x.top.code = cgPutB0.blk_code.drop 1 ∨ x.top.code = cgMainB0.blk_code.drop 3 → SlotG x) ∧
  (x.top.code = cgMainB0.blk_code.drop 3 →
    ∃ ag aid pp ow, Maps.lookup gpId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ag.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

/-- **What the run invariant must give at each reached position of g8_callee_global.** -/
def G8cgFacts (x : VPos) : Prop := G8cgShape x ∧ G8cgState x

theorem g8cgShape_of_reach {F : FTab} {x : VPos} (h : Reach6 cgP F x) : G8cgShape x := cg_shape h

set_option maxRecDepth 10000 in
/-- **The nine head shapes of a `G8cgShape` position.** -/
theorem cg_heads {x : VPos} (h : G8cgShape x) :
    x.top.code = [] ∨
    (∃ m c, x.top.code = ((IId aId, INSTR_Alloca i32 [al4]), m) :: c ∧ x.top.code = cgMainB0.blk_code) ∨
    (∃ m c, x.top.code =
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m) :: c) ∨
    (∃ md c, x.top.code = callPut1 md :: c ∧ x.top.code = cgMainB0.blk_code.drop 2) ∨
    (∃ m c, x.top.code = ((IId qId, INSTR_Load ptrT (ptrT, gpE) [al8]), m) :: c ∧
      x.top.code = cgMainB0.blk_code.drop 3) ∨
    (∃ m c, x.top.code =
      ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m) :: c) ∨
    (∃ m c, x.top.code = ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m) :: c) ∨
    (∃ m c, x.top.code =
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m) :: c) ∨
    (∃ m c, x.top.code = ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, gpE) [al8]), m) :: c ∧
      x.top.code = cgPutB0.blk_code.drop 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  rcases h with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl h0
  · have hk' := hk
    rw [hm] at hk
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inl ⟨_, _, hk, by simpa using hk'⟩)
    · exact .inr (.inr (.inl ⟨_, _, hk⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, hk, hk'⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, hk, hk'⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))))
    · exact .inl (by rw [hk]; simp)
  · have hk' := hk
    rw [hg] at hk
    rcases k with _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, hk, hk'⟩)))))))
    · exact .inl (by rw [hk]; simp)

/-- `@put` is not an intrinsic. -/
theorem hni_put : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (EXP_Ident (ID_Global putName) : exp dtyp) = none := by
  simp [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint_put]

/-- The call of `@put` is not `malloc`. -/
theorem headMalloc_callPut1 {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callPut1 md :: c) : GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc; rw [h]; simp [GlueF4.isMallocExp, hni_put]

/-- The call of `@put` is not `free`. -/
theorem headFree_callPut1 {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callPut1 md :: c) : GlueF4.headFree x = none := by
  unfold GlueF4.headFree; rw [h]; simp [GlueF4.isFreeExp, hni_put]

/-- The call of `@put` is not a memory intrinsic. -/
theorem headMemIntr_callPut1 {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callPut1 md :: c) : GlueF4.headMemIntr x = none := by
  unfold GlueF4.headMemIntr; rw [h]
  simp [Equiv.Corr.memIntr?, hint_put]

set_option maxRecDepth 10000 in
/-- **The access table of g8_callee_global**: only `@gp` is accessed, at `@put`'s `store` and at
`@main`'s `load`. -/
theorem cg_accessOps {x : VPos} (h : G8cgShape x) :
    headAccessOps x = [] ∨
      ((x.top.code = cgPutB0.blk_code.drop 1 ∨ x.top.code = cgMainB0.blk_code.drop 3) ∧
        headAccessOps x = [(ptrT, gpE)]) := by
  rcases cg_heads h with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · have hi := headMemIntr_callPut1 h
    exact .inl (by unfold headAccessOps headAccess; rw [hi, h]; rfl)
  · exact .inr ⟨.inr hk, by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl⟩
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inr ⟨.inl hk, by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl⟩

/-- A bound global evaluates to its binding. -/
theorem evalTo_gp {F : FTab} {x : VPos} {t : Option dtyp} {v : dvalue}
    (h : Maps.lookup gpId (globals x.st) = some v) : EvalTo F t gpE x.st v :=
  Equiv.Whole.FnF4Examples.SetpH.evalTo_global h

/-- **NoWildAccess, per position**: `@gp` holds an allocation pointer where it is accessed. -/
theorem not_badWild_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ BadWild F x := by
  rintro ⟨o, a, ho, hev, hw⟩
  rcases cg_accessOps hx.1 with h0 | ⟨hk, he⟩
  · rw [h0] at ho; exact List.not_mem_nil ho
  rw [he, List.mem_singleton] at ho
  subst ho
  obtain ⟨ag, aid, hl, -⟩ := hx.2.2.2.2.1 hk
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_gp hl)
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this; cases hw

/-- **NoDanglingObs, per position**: `@gp`'s allocation is live where it is accessed. -/
theorem not_badDangling_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid', ho, hev, hp, hnl⟩
  rcases cg_accessOps hx.1 with h0 | ⟨hk, he⟩
  · rw [h0] at ho; exact List.not_mem_nil ho
  rw [he, List.mem_singleton] at ho
  subst ho
  obtain ⟨ag, aid, hl, hlive, -⟩ := hx.2.2.2.2.1 hk
  rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_gp hl)] at hp
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  exact hnl hlive

set_option maxRecDepth 10000 in
/-- **StoreInRange, per position**: the stored `%p` is in `[0, 2^64)`; every `ptrtoint` is to
`i64`. -/
theorem storeInRange_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a, hc, hev, hav, hnr⟩
    rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    rw [h] at hc
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hc
    obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
    obtain ⟨A, pr, hl, h0, h1⟩ := hx.2.2.2.1 hk
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hav
    simp only [ptrLeaves, List.mem_singleton] at hav
    subst hav
    exact hnr ⟨h0, h1⟩
  · rintro ⟨id, t, e, sz, md, c', a, hc, hsz, -⟩
    rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ <;> rw [h] at hc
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
/-- **NoPtrMix, per position**: at `@main`'s `load`, `@gp`'s 8 bytes are one pointer's bytes. -/
theorem not_badPtrMix_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, hev, ho, hbs⟩
  rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals try (rw [h] at hc; simp at hc; done)
  rw [h] at hc
  simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hc
  obtain ⟨⟨⟨-, rfl, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨ag, aid, pp, ow, hl, h8⟩ := hx.2.2.2.2.2 hk
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_gp hl)
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this
  simp only [ptrOffs, List.mem_singleton] at ho
  subst ho
  unfold Equiv.Ops.memV at h8
  unfold vmem at hbs
  have e8 : ∀ j : Nat, j < 8 → read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory
      (Z.ofInt (ag.toInt + ((j : Nat) : Int))) = some (BYTE_Pointer pp (N.ofNat j), ow) := h8
  have b0 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 0)) =
      some (BYTE_Pointer pp (N.ofNat 0), ow) := e8 0 (by decide)
  have b1 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 1)) =
      some (BYTE_Pointer pp (N.ofNat 1), ow) := e8 1 (by decide)
  have b2 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 2)) =
      some (BYTE_Pointer pp (N.ofNat 2), ow) := e8 2 (by decide)
  have b3 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 3)) =
      some (BYTE_Pointer pp (N.ofNat 3), ow) := e8 3 (by decide)
  have b4 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 4)) =
      some (BYTE_Pointer pp (N.ofNat 4), ow) := e8 4 (by decide)
  have b5 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 5)) =
      some (BYTE_Pointer pp (N.ofNat 5), ow) := e8 5 (by decide)
  have b6 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 6)) =
      some (BYTE_Pointer pp (N.ofNat 6), ow) := e8 6 (by decide)
  have b7 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (ag.toInt + 7)) =
      some (BYTE_Pointer pp (N.ofNat 7), ow) := e8 7 (by decide)
  simp [List.range, List.range.loop] at hbs
  change List.mapM _ ([0, 1, 2, 3, 4, 5, 6, 7] : List Int) = some bs at hbs
  simp only [List.mapM_cons, List.mapM_nil, b0, b1, b2, b3, b4, b5, b6, b7, Option.map_some] at hbs
  simp at hbs
  subst hbs
  exact ⟨pp, rfl⟩

set_option maxRecDepth 10000 in
/-- **NoInboundsWild (clause 7), per position**: no `getelementptr`. -/
theorem not_badInboundsWild_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, hc, -⟩
  rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ <;> (rw [h] at hc; simp at hc)

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca` arm, per position**: at `@main`'s `alloca`, keys below `B` give
LLVM2Lean's acceptance of Vellvm's next address; the call of `@put` is not `malloc`. -/
theorem notBadPlace_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c', n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    obtain ⟨B, hB1, hB2, hKB⟩ := hx.2.1 hk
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
    · exact h (F6RunHypInstClauses.placeOk_next 4 (.inl rfl) hB1 (by omega) hKB _ (by decide))
  · rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
    all_goals first
      | (rw [headMalloc_callPut1 h] at hm; cases hm)
      | (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 100000 in
/-- **NoUnnamedAddrObs for `g8_callee_global.ll`**: no `unnamed_addr` global or definition. -/
theorem noUnnamedAddrObs_cg : NoUnnamedAddrObs cgP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_cg]; decide +kernel)
    (by rw [lower_cg]; decide +kernel)

theorem lowBound_cg : Equiv.Ops.MemInvInitF4.lowBound (lower cgP) < 100 := by
  rw [lower_cg]; decide +kernel

open Equiv.Whole.NotBadPlaceInitGen (GlobalsSized) in
set_option maxRecDepth 100000 in
/-- `@gp` (a pointer global) is `GlobalsSized`: alloc size 8 = store size 8, alignment 8 ∣ 8. -/
theorem globalsSized_cg : GlobalsSized (lower cgP) := by
  intro g hg tl htl
  rw [lower_cg, cg_facts.2.1, List.mem_singleton] at hg
  subst hg
  obtain ⟨-, hty, -, -, hga, -⟩ := cgGp_facts
  rw [hty] at htl ⊢
  have h0 : Equiv.Bridge.toTy? (DTYPE_Base DTYPE_Pointer) = some (.ptr 0) := rfl
  rw [h0] at htl
  cases htl
  unfold globalAlignL
  rw [hga]
  exact ⟨by decide +kernel, by decide +kernel⟩


set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `g8_callee_global.ll`** (no run invariant needed).
`@gp` is the only global: Vellvm places it at a positive address, aligned to `ptr`'s preferred
alignment 8, owning 8 bytes below `lowBound`, so the three disjuncts of `BadPlaceInit`'s global arm
fail (equal sizes, below `argvLow`, `Static` at alignment `globalAlignL = 8`). The addresses of
`@put` and `@main` are below `lowBound`, as in `notBadPlaceInit_cs`.
By `NotBadPlaceInitGen.notBadPlaceInit_gen6` with `globalsSized_cg`. -/
theorem notBadPlaceInit_cg (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower cgP) F s0 a) : ¬ BadPlaceInit (lower cgP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen6 (by rw [lower_cg]; decide +kernel) (by rw [lower_cg]; decide +kernel)
    (by rw [lower_cg]; decide +kernel)
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_cg corrP_cg)
    (by rw [lower_cg]; decide +kernel) (by rw [lower_cg]; decide +kernel) _ cgMainDf rfl
    (by rw [lower_cg, cg_facts.1]; simp) cg_facts.2.2.2.2.2.2.2.1
    (by have := lowBound_cg; unfold argvLow; omega) globalsSized_cg F s0 a hP

/-! ## F4's clauses (`RunHypF4At`), per position -/

/-- The access through `@gp` (`store ptr %p, ptr @gp` in `@put` or `load ptr, ptr @gp` in `@main`)
is in range and aligned against `@gp`'s own entry in the log with globals. -/
theorem access_gp_ok {F : FTab} {y : VPos} {ag : Z} {aid : N}
    (hA : headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, gpE))
    (hl : Maps.lookup gpId (globals y.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))))
    (hlog : y.log aid = some ⟨ag, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT,
      declAlign ptrT []⟩)
    (h0 : 0 ≤ ag.toInt) (hhi : ag.toInt + 8 ≤ 2 ^ 64) : ¬ Bad F y := by
  have hss8 : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat : Int) = 8 := by
    decide +kernel
  refine Equiv.Whole.FnF4Examples.FnCallRH.access_bad_okE ag aid _ hA (evalTo_gp hl) hlog h0
    (by rw [hss8]; exact hhi) ?_ ?_
  · simp only [Int.sub_self]; decide +kernel
  · simp only [Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩

set_option maxRecDepth 10000 in
/-- **F4's clause 1 (`RunHypF3.Bad` over `withLogG`), per position**: the `alloca` is within the
budget; the `store` and the `load` through `@gp` are in range and aligned against `@gp`'s entry
in `logG`; no `getelementptr`. -/
theorem not_bad_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) :
    ¬ Bad F (GlueF4.withLogG (lower cgP) x) := by
  have hy : (GlueF4.withLogG (lower cgP) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower cgP) x).st = x.st := rfl
  have hyl : ∀ aid, (GlueF4.withLogG (lower cgP) x).log aid = GlueF4.logG (lower cgP) x aid :=
    fun _ => rfl
  obtain ⟨hS, hK, -, -, hG, -⟩ := hx
  have hG' : x.top.code = cgPutB0.blk_code.drop 1 ∨ x.top.code = cgMainB0.blk_code.drop 3 →
      ∃ ag aid, Maps.lookup gpId (globals (GlueF4.withLogG (lower cgP) x).st) =
          some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))) ∧
        (GlueF4.withLogG (lower cgP) x).log aid = some ⟨ag,
          Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT []⟩ ∧
        0 ≤ ag.toInt ∧ ag.toInt + 8 ≤ 2 ^ 64 := fun hk => by
    obtain ⟨ag, aid, hl, -, hlog, h0, hhi⟩ := hG hk
    exact ⟨ag, aid, hl, by rw [hyl]; exact hlog, h0, hhi⟩
  generalize GlueF4.withLogG (lower cgP) x = y at hy hys hyl hG' ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  have hop : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → headAccess y = none →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hA hg hal => F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hc hg) (not_badAlign_of_none hA) (not_badBound_of_head hc hal)
  have hg' : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c →
      headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, gpE) →
      (x.top.code = cgPutB0.blk_code.drop 1 ∨ x.top.code = cgMainB0.blk_code.drop 3) → ¬ Bad F y := by
    intro i c hc hA hk
    obtain ⟨ag, aid, hl, hlog, h0, hhi⟩ := hG' hk
    exact access_gp_ok hA hl hlog h0 hhi
  rcases cg_heads hS with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ <;> rw [← hyc] at h
  · exact F6RunHypInstF4.not_bad_nil h
  · -- `%a = alloca i32, align 4`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK hk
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
    exact hno (allocOk_cs hB1 hB2 hKB 4 4 (.inl rfl) (by decide))
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- the call of `@put`: not a memory intrinsic, accesses nothing
    exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- `%q = load ptr, ptr @gp, align 8`
    exact hg' h (by unfold headAccess; rw [h]) (.inr hk)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- `store ptr %p, ptr @gp, align 8` in `@put`
    exact hg' h (by unfold headAccess; rw [h]) (.inl hk)

/-- **F4's clause 2 (`BadConstWrite`)**: the only global, `@gp`, is not `constant`. -/
theorem not_badConstWrite_cg (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower cgP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, hc, -⟩
  rw [lower_cg, cg_facts.2.1, List.mem_singleton] at hg
  subst hg
  rw [cgGp_facts.2.2.1] at hc
  cases hc

set_option maxRecDepth 10000 in
/-- **F4's clause 3 (`BadBoundMalloc`)**: the only call is of `@put`, not `malloc`. -/
theorem not_badBoundMalloc_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hm, -⟩
  rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals first
    | (rw [headMalloc_callPut1 h] at hm; cases hm)
    | (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 10000 in
/-- **F4's clause 4 (`BadPutsByte`)**: the only call passes `%x`, an `i64` there (`G8cgState`), so
its argument is not a pointer. -/
theorem not_badPutsByte_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ GlueF4.BadPutsByte F x := by
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c', fv, sp, j, d, hc, -, -, hev, -⟩
  rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals rw [h] at hc
  all_goals try (simp at hc; done)
  simp only [callPut1, List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at hc
  obtain ⟨⟨⟨-, -, ⟨⟨⟨rfl, rfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨i, hi⟩ := hx.2.2.1 hk
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hi)
  cases this

set_option maxRecDepth 10000 in
/-- **F4's clause 5 (`BadIntrAccess`)**: the only call is of `@put`, not a memory intrinsic. -/
theorem not_badIntrAccess_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) :
    ¬ GlueF4.BadIntrAccess (lower cgP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals first
    | (rw [headMemIntr_callPut1 h] at hm; cases hm)
    | (unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 10000 in
/-- **F4's clause 6 (`BadFree`)**: the only call is of `@put`, not `free`. -/
theorem not_badFree_cg {F : FTab} {x : VPos} (hx : G8cgFacts x) : ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hm, -⟩
  rcases cg_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals first
    | (rw [headFree_callPut1 h] at hm; cases hm)
    | (unfold GlueF4.headFree at hm; rw [h] at hm; cases hm)

/-! ## Assembly -/

/-- **`RunHypF4At (Reach6 cgP)` from `G8cgFacts`** at every reached position: F4's six clauses. -/
theorem runHypF4At_g8cg_of (hI : ∀ F x, Reach6 cgP F x → G8cgFacts x) :
    FnF4.RunHypF4At (Equiv.Corr.lower cgP) (Reach6 cgP) :=
  ⟨fun F x hR => not_bad_cg (hI F x hR), fun F x _ => not_badConstWrite_cg F x,
    fun F x hR => not_badBoundMalloc_cg (hI F x hR), fun F x hR => not_badPutsByte_cg (hI F x hR),
    fun F x hR => not_badIntrAccess_cg (hI F x hR), fun F x hR => not_badFree_cg (hI F x hR)⟩

/-- **`RunHypF6 cgP` from the per-position facts**: all eight conjuncts (F4's part, F6's six
clauses and clause 7, `NoInboundsWild`). -/
theorem runHypF6_g8cg_of (hI : ∀ F x, Reach6 cgP F x → G8cgFacts x) : RunHypF6 cgP :=
  ⟨runHypF4At_g8cg_of hI,
    ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_cg F s0 a hP,
      fun F x hR => notBadPlace_cg (hI F x hR)⟩,
    fun F x hR => storeInRange_cg (hI F x hR),
    fun F x hR => not_badWild_cg (hI F x hR),
    noUnnamedAddrObs_cg,
    fun F x hR => not_badDangling_cg (hI F x hR),
    fun F x hR => not_badPtrMix_cg (hI F x hR),
    fun F x hR => not_badInboundsWild_cg (hI F x hR)⟩

/-- **`RunHypF6 cgP` from the state facts alone**: the shape is `cg_shape` (`twoFrame_reach`). -/
theorem runHypF6_g8cg_of_state (hS : ∀ F x, Reach6 cgP F x → G8cgState x) : RunHypF6 cgP :=
  runHypF6_g8cg_of fun F x hR => ⟨g8cgShape_of_reach hR, hS F x hR⟩

end clauses

end corpus
end Equiv.Whole.RunHypG8cgF6
