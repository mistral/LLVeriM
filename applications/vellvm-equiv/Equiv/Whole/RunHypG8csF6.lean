import Equiv.Whole.ReachTwoFrameF6
import Equiv.Whole.F6Examples
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.F6RunHypInstF4
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `RunHypF6` for `g8_callee_store.ll` from per-position facts

`g8_callee_store.ll` (`fixtures/f6-g8/`, `csP`) has two frames. `@main` runs
`%a = alloca i32`, `%s = alloca ptr`, `%x = ptrtoint ptr %a to i64`, `call void @put(ptr %s, i64 %x)`,
`%q = load ptr, ptr %s`, `%y = ptrtoint ptr %q to i64`, `%c = icmp eq i64 %y, %x`, and branches to
two `ret` blocks. `@put` runs `%p = inttoptr i64 %x to ptr` and `store ptr %p, ptr %s`. So the callee
stores a wildcard pointer into the caller's `alloca`, and the caller reloads it.

This file reduces every clause of `RunHypF6 csP` (F4's six clauses, F6's six clauses and clause 7,
`NoInboundsWild`) to a per-position fact `G8csFacts := G8csShape ∧ G8csState`. The split is the
one used for g8_ret (`RunHypG8retF6.G8Shape`/`G8State`).

* `G8csShape x`: the top frame's code is empty, a suffix of `@main`'s entry block, or a suffix of
  `@put`'s block. `cs_shape` (through `ReachTwoFrameF6.twoFrame_reach`, with `cs_hyp`) discharges
  it at every `Reach6 csP` position.
* `G8csState x`, the state facts the clauses read, kept as a premise:
  * at `@main`'s two `alloca`s, Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20`
    (AddrAdmissible's `alloca` arm and F4's `BadBound`);
  * at `@put`'s `store`, `%p` is a pointer whose address is in `[0, 2^64)` (`StoreInRange`);
  * at `@put`'s `store` and `@main`'s `load`, `%s` is `SlotS`: an allocation pointer of a live id,
    logged as the `alloca`'s 8-byte entry, inside `[0, 2^64)` (`BadAccess`/`BadAlign`,
    `NoWildAccess`, `NoDanglingObs`);
  * at `@main`'s `load`, `%s`'s 8 bytes are one pointer's bytes in order (`NoPtrMix`).

  None of these facts is false on the probe's run: `%s`'s slot is `@main`'s own live `alloca`
  in both frames, and the wildcard pointer `%p` is only stored and reloaded, never used as an
  access base.

Clauses with no state premise: the call of `@put` has two arguments, so it is neither `malloc`,
`free` nor `puts` (`BadPutsByte` cannot match a two-argument call), and it is not a memory intrinsic
(`hint_put`). There is no global (`logG_cs`, `not_badConstWrite_cs`, `notBadPlaceInit_cs`) and no
`getelementptr`.

Results: `cs_heads`, the per-clause lemmas, `runHypF4At_g8cs_of`,
`runHypF6_g8cs_of : (∀ F x, Reach6 csP F x → G8csFacts x) → RunHypF6 csP` and
`runHypF6_g8cs_of_state`, whose only premise is `G8csState`.

Scope: the LLVM2Lean side does not appear here (`RunHypF6` is a Vellvm-side hypothesis), and
`G8csState` is a premise, not proved from a run invariant.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG8csF6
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

def csP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6-g8/g8_callee_store.v.ast"
def csV : VProg := vellvm_prog% "fixtures/f6-g8/g8_callee_store.v.ast"
def csM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6-g8/g8_callee_store.ll"
theorem inF6_cs : Equiv.Fragment.InF6 csP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_cs : lower csP = csV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "put")) (callee_attrs csP) = some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs csP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs csP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, csP, csV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

theorem corrP_cs : CorrP csP csM :=
  ⟨lower_cs ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

section facts
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

abbrev putName : raw_id := Name (string% "put")

def csPutDf : definition dtyp (cfg dtyp) := csV.m_definitions[0]!
def csMainDf : definition dtyp (cfg dtyp) := csV.m_definitions[1]!
def csPutB0 : block dtyp := (blks (df_instrs csPutDf))[0]!
def csMainB0 : block dtyp := (blks (df_instrs csMainDf))[0]!
def csYesB : block dtyp := (blks (df_instrs csMainDf))[1]!
def csNoB : block dtyp := (blks (df_instrs csMainDf))[2]!

/-- The call of `@put` in `@main`. -/
abbrev callPut (md : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global putName))
    [((ptrT, locE sId), []), ((i64, locE xId), [])] [] []), md)

set_option maxRecDepth 10000 in
theorem cs_facts : csV.m_definitions = [csPutDf, csMainDf] ∧ csV.m_globals = [] ∧
    csV.m_declarations = [] ∧
    RM.find (init (df_instrs csPutDf)) (ocfg_map (blks (df_instrs csPutDf))) = some csPutB0 ∧
    RM.find (init (df_instrs csMainDf)) (ocfg_map (blks (df_instrs csMainDf))) = some csMainB0 ∧
    df_args csMainDf = [] ∧ dc_name (df_prototype csPutDf) = putName ∧
    dc_name (df_prototype csMainDf) = Name (string.ofString "main") ∧
    blks (df_instrs csPutDf) = [csPutB0] ∧ blks (df_instrs csMainDf) = [csMainB0, csYesB, csNoB] ∧
    csYesB.blk_code = [] ∧ csNoB.blk_code = [] ∧
    (∃ mdI mdS, csPutB0.blk_code =
      [((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), mdI),
       ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), mdS)]) ∧
    ∃ m1 m2 m3 mdC m5 m6 m7, csMainB0.blk_code =
      [((IId aId, INSTR_Alloca i32 [al4]), m1),
       ((IId sId, INSTR_Alloca ptrT [al8]), m2),
       ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3),
       callPut mdC,
       ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m5),
       ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m6),
       ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m7)] :=
  ⟨by unfold csPutDf csMainDf csV; rfl, rfl, rfl, rfl, rfl, by unfold csMainDf csV; rfl,
    by unfold csPutDf csV; rfl, by rw [Equiv.Sim.VMainF1.main_str]; unfold csMainDf csV; rfl,
    by unfold csPutB0 csPutDf csV; rfl, by unfold csMainB0 csYesB csNoB csMainDf csV; rfl, rfl, rfl,
    ⟨_, _, rfl⟩, _, _, _, _, _, _, _, rfl⟩

/-! ## g8_callee_store is a two-frame program -/

theorem putName_ne_main : putName ≠ Name (string.ofString "main") := by decide +kernel

/-- The only call of `@main` names `@put`. -/
theorem main_call_put {i : VInstrT} {id : instr_id} {dt : dtyp} {n : raw_id}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    (hi : i = ((id, INSTR_Call (dt, EXP_Ident (ID_Global n)) args anns obs), md))
    (h : ∃ b ∈ blks (df_instrs csMainDf), i ∈ b.blk_code) : n = putName := by
  obtain ⟨b, hb, hi'⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, hy, hn, -, m1, m2, m3, mdC, m5, m6, m7, hm⟩ := cs_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · rw [hm] at hi'; subst hi
    simp [callPut] at hi'
    exact hi'.1.2.1.2
  · rw [hy] at hi'; cases hi'
  · rw [hn] at hi'; cases hi'

/-- `@put`'s code has no call. -/
theorem put_noCall {i : VInstrT} (h : ∃ b ∈ blks (df_instrs csPutDf), i ∈ b.blk_code) : isCall i = false := by
  obtain ⟨b, hb, hi⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, hbl, -, -, -, ⟨mdI, mdS, hg⟩, -⟩ := cs_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; rw [hg] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl

/-- **The closure hypotheses at g8_callee_store**: `@main`'s frames call only `@put`, whose
frames call nothing. -/
theorem cs_hyp : TwoFrameHyp (lower csP) (InDef csMainDf) (InDef csPutDf) where
  mDrop _ _ _ h hc := h.drop hc
  mJump _ _ _ h _ hb := h.jump hb
  gDrop _ _ _ h hc := h.drop hc
  gJump _ _ _ h _ hb := h.jump hb
  call fr id dt dfg args anns obs md c b0 va hM hc hdm hb0 := by
    have hn := main_call_put rfl (inDef_mem hM hc)
    obtain ⟨hdefs, -⟩ := cs_facts
    rw [lower_cs, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl
    · exact InDef.entry hb0 va
    · obtain ⟨-, -, -, -, -, -, -, hmain, -⟩ := cs_facts
      exact absurd (hn ▸ hmain) putName_ne_main
  gNoCall fr i c hG hc hcall _ _ := by
    rw [put_noCall (inDef_mem hG hc)] at hcall; cases hcall

theorem cs_entry (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hdf : df ∈ (lower csP).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    InDef csMainDf (entryFrm df b0 va) := by
  obtain ⟨hdefs, -, -, -, -, -, hg, -⟩ := cs_facts
  rw [lower_cs, hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl
  · exact absurd (hg ▸ hn) putName_ne_main
  · exact InDef.entry hb va

/-- **Every reached position of g8_callee_store is a two-frame position.** -/
theorem cs_twoFrame {F : FTab} {x : VPos} (h : Reach6 csP F x) :
    TwoFrameInv (InDef csMainDf) (InDef csPutDf) x :=
  twoFrame_reach cs_hyp cs_entry h

/-- **The code shape at g8_callee_store**: a suffix of `@main`'s entry block or of `@put`'s
block, or a terminator. -/
theorem cs_shape {F : FTab} {x : VPos} (h : Reach6 csP F x) :
    x.top.code = [] ∨ (∃ k, x.top.code = csMainB0.blk_code.drop k) ∨
      ∃ k, x.top.code = csPutB0.blk_code.drop k := by
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hy, hn, -⟩ := cs_facts
  have htop : InDef csMainDf x.top ∨ InDef csPutDf x.top := by
    rcases cs_twoFrame h with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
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

/-- **The code shape at a position of g8_callee_store** (discharged by `cs_shape`). -/
def G8csShape (x : VPos) : Prop :=
  x.top.code = [] ∨ (∃ k, x.top.code = csMainB0.blk_code.drop k) ∨ ∃ k, x.top.code = csPutB0.blk_code.drop k

/-- `%s`'s slot: an allocation pointer `(as, some [aid])` of a live id, logged as the `alloca`'s
own 8-byte entry, inside `[0, 2^64)`. -/
def SlotS (x : VPos) : Prop :=
  ∃ as aid, Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
    VLiveAid x.st.1 aid ∧
    x.log aid = some ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT [al8]⟩ ∧
    0 ≤ as.toInt ∧ as.toInt + 8 ≤ 2 ^ 64

/-- **The state facts at a position of g8_callee_store**:
* at `@main`'s two `alloca`s, Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20`;
* at `@put`'s `store` (`csPutB0.blk_code.drop 1`), `%p` is a pointer with address in `[0, 2^64)`;
* at `@put`'s `store` and at `@main`'s `load` (`csMainB0.blk_code.drop 4`), `%s` is `SlotS`;
* at `@main`'s `load`, `%s`'s 8 bytes are one pointer's bytes in order. -/
def G8csState (x : VPos) : Prop :=
  (x.top.code = csMainB0.blk_code ∨ x.top.code = csMainB0.blk_code.drop 1 →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (x.top.code = csPutB0.blk_code.drop 1 →
    ∃ A pr, Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, pr))) ∧
      0 ≤ A.toInt ∧ A.toInt < 2 ^ 64) ∧
  (x.top.code = csPutB0.blk_code.drop 1 ∨ x.top.code = csMainB0.blk_code.drop 4 → SlotS x) ∧
  (x.top.code = csMainB0.blk_code.drop 4 →
    ∃ as aid pp ow, Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

/-- **What the run invariant must give at each reached position of g8_callee_store.** -/
def G8csFacts (x : VPos) : Prop := G8csShape x ∧ G8csState x

theorem g8csShape_of_reach {F : FTab} {x : VPos} (h : Reach6 csP F x) : G8csShape x := cs_shape h

set_option maxRecDepth 10000 in
/-- **The ten head shapes of a `G8csShape` position.** -/
theorem cs_heads {x : VPos} (h : G8csShape x) :
    x.top.code = [] ∨
    (∃ m c, x.top.code = ((IId aId, INSTR_Alloca i32 [al4]), m) :: c ∧ x.top.code = csMainB0.blk_code) ∨
    (∃ m c, x.top.code = ((IId sId, INSTR_Alloca ptrT [al8]), m) :: c ∧
      x.top.code = csMainB0.blk_code.drop 1) ∨
    (∃ m c, x.top.code =
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m) :: c) ∨
    (∃ md c, x.top.code = callPut md :: c) ∨
    (∃ m c, x.top.code = ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m) :: c ∧
      x.top.code = csMainB0.blk_code.drop 4) ∨
    (∃ m c, x.top.code =
      ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m) :: c) ∨
    (∃ m c, x.top.code = ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m) :: c) ∨
    (∃ m c, x.top.code =
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m) :: c) ∨
    (∃ m c, x.top.code = ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m) :: c ∧
      x.top.code = csPutB0.blk_code.drop 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, m1, m2, m3, mdC, m5, m6, m7, hm⟩ := cs_facts
  rcases h with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl h0
  · have hk' := hk
    rw [hm] at hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inl ⟨_, _, hk, by simpa using hk'⟩)
    · exact .inr (.inr (.inl ⟨_, _, hk, hk'⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, hk⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk, hk'⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩)))))))
    · exact .inl (by rw [hk]; simp)
  · have hk' := hk
    rw [hg] at hk
    rcases k with _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, hk, hk'⟩))))))))
    · exact .inl (by rw [hk]; simp)

theorem hint_put : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "put") = none := by
  decide +kernel

/-- The call of `@put` has two arguments: not `malloc`. -/
theorem headMalloc_callPut {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callPut md :: c) : GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc; rw [h]

/-- The call of `@put` has two arguments: not `free`. -/
theorem headFree_callPut {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callPut md :: c) : GlueF4.headFree x = none := by
  unfold GlueF4.headFree; rw [h]

/-- The call of `@put` is not a memory intrinsic. -/
theorem headMemIntr_callPut {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callPut md :: c) : GlueF4.headMemIntr x = none := by
  unfold GlueF4.headMemIntr; rw [h]
  simp [Equiv.Corr.memIntr?, hint_put]

set_option maxRecDepth 10000 in
/-- **The access table of g8_callee_store**: only `%s` is accessed, at `@put`'s `store` and at
`@main`'s `load`. -/
theorem cs_accessOps {x : VPos} (h : G8csShape x) :
    headAccessOps x = [] ∨
      ((x.top.code = csPutB0.blk_code.drop 1 ∨ x.top.code = csMainB0.blk_code.drop 4) ∧
        headAccessOps x = [(ptrT, locE sId)]) := by
  rcases cs_heads h with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · have hi := headMemIntr_callPut h
    exact .inl (by unfold headAccessOps headAccess; rw [hi, h]; rfl)
  · exact .inr ⟨.inr hk, by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl⟩
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)
  · exact .inr ⟨.inl hk, by unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl⟩

/-- A local bound to a value evaluates to it. -/
theorem evalTo_local {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

/-- **NoWildAccess, per position**: `%s` holds an allocation pointer where it is accessed. -/
theorem not_badWild_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ BadWild F x := by
  rintro ⟨o, a, ho, hev, hw⟩
  rcases cs_accessOps hx.1 with h0 | ⟨hk, he⟩
  · rw [h0] at ho; exact List.not_mem_nil ho
  rw [he, List.mem_singleton] at ho
  subst ho
  obtain ⟨as, aid, hl, -⟩ := hx.2.2.2.1 hk
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this; cases hw

/-- **NoDanglingObs, per position**: `%s`'s allocation is live where it is accessed. -/
theorem not_badDangling_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid', ho, hev, hp, hnl⟩
  rcases cs_accessOps hx.1 with h0 | ⟨hk, he⟩
  · rw [h0] at ho; exact List.not_mem_nil ho
  rw [he, List.mem_singleton] at ho
  subst ho
  obtain ⟨as, aid, hl, hlive, -⟩ := hx.2.2.2.1 hk
  rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hp
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  exact hnl hlive

set_option maxRecDepth 10000 in
/-- **StoreInRange, per position**: the stored `%p` is in `[0, 2^64)`; every `ptrtoint` is to
`i64`. -/
theorem storeInRange_cs {F : FTab} {x : VPos} (hx : G8csFacts x) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a, hc, hev, hav, hnr⟩
    rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    rw [h] at hc
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hc
    obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
    obtain ⟨A, pr, hl, h0, h1⟩ := hx.2.2.1 hk
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hav
    simp only [ptrLeaves, List.mem_singleton] at hav
    subst hav
    exact hnr ⟨h0, h1⟩
  · rintro ⟨id, t, e, sz, md, c', a, hc, hsz, -⟩
    rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ <;> rw [h] at hc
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
/-- **NoPtrMix, per position**: at `@main`'s `load`, `%s`'s 8 bytes are one pointer's bytes. -/
theorem not_badPtrMix_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, hev, ho, hbs⟩
  rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals try (rw [h] at hc; simp at hc; done)
  rw [h] at hc
  simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hc
  obtain ⟨⟨⟨-, rfl, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨as, aid, pp, ow, hl, h8⟩ := hx.2.2.2.2 hk
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this
  simp only [ptrOffs, List.mem_singleton] at ho
  subst ho
  unfold Equiv.Ops.memV at h8
  unfold vmem at hbs
  have e8 : ∀ j : Nat, j < 8 → read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory
      (Z.ofInt (as.toInt + ((j : Nat) : Int))) = some (BYTE_Pointer pp (N.ofNat j), ow) := h8
  have b0 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 0)) =
      some (BYTE_Pointer pp (N.ofNat 0), ow) := e8 0 (by decide)
  have b1 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 1)) =
      some (BYTE_Pointer pp (N.ofNat 1), ow) := e8 1 (by decide)
  have b2 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 2)) =
      some (BYTE_Pointer pp (N.ofNat 2), ow) := e8 2 (by decide)
  have b3 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 3)) =
      some (BYTE_Pointer pp (N.ofNat 3), ow) := e8 3 (by decide)
  have b4 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 4)) =
      some (BYTE_Pointer pp (N.ofNat 4), ow) := e8 4 (by decide)
  have b5 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 5)) =
      some (BYTE_Pointer pp (N.ofNat 5), ow) := e8 5 (by decide)
  have b6 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 6)) =
      some (BYTE_Pointer pp (N.ofNat 6), ow) := e8 6 (by decide)
  have b7 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 7)) =
      some (BYTE_Pointer pp (N.ofNat 7), ow) := e8 7 (by decide)
  simp [List.range, List.range.loop] at hbs
  change List.mapM _ ([0, 1, 2, 3, 4, 5, 6, 7] : List Int) = some bs at hbs
  simp only [List.mapM_cons, List.mapM_nil, b0, b1, b2, b3, b4, b5, b6, b7, Option.map_some] at hbs
  simp at hbs
  subst hbs
  exact ⟨pp, rfl⟩

set_option maxRecDepth 10000 in
/-- **NoInboundsWild (clause 7), per position**: no `getelementptr`. -/
theorem not_badInboundsWild_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, hc, -⟩
  rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ <;> (rw [h] at hc; simp at hc)

/-- `csP`'s `lowBound` is small. -/
theorem lowBound_cs : Equiv.Ops.MemInvInitF4.lowBound (lower csP) < 100 := by
  rw [lower_cs]; decide +kernel

/-- The keys-below fact at `@main`'s two `alloca`s, in the `< 2^40` form of AddrAdmissible. -/
theorem keys_cs {x : VPos} (hx : G8csFacts x)
    (hk : x.top.code = csMainB0.blk_code ∨ x.top.code = csMainB0.blk_code.drop 1) :
    ∃ B, 1 ≤ B ∧ B < 2 ^ 40 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B :=
  let ⟨B, h1, h2, h3⟩ := hx.2.1 hk; ⟨B, h1, by omega, h3⟩

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca` arm, per position**: at `@main`'s two `alloca`s, keys below `B`
give LLVM2Lean's acceptance of Vellvm's next address; the call of `@put` is not `malloc`. -/
theorem notBadPlace_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c', n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    · obtain ⟨B, hB1, hB2, hKB⟩ := keys_cs hx (.inl hk)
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
    · obtain ⟨B, hB1, hB2, hKB⟩ := keys_cs hx (.inr hk)
      rw [h] at hc
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hc
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hc
      have hn1 : n = 1 := hn
      subst hn1
      have e1 : allocaAlignL ptrT [al8] = some 8 := by decide +kernel
      rw [e1] at hal; cases hal
      have e2 : Equiv.Bridge.toTy? ptrT = some (.ptr 0) := rfl
      rw [e2] at htl; cases htl
      have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
      rw [e3] at hbad
      rcases hbad with h | h
      · exact h (by decide +kernel)
      · exact h (F6RunHypInstClauses.placeOk_next 8 (.inr rfl) hB1 hB2 hKB _ (by decide))
  · rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
    all_goals first
      | (rw [headMalloc_callPut h] at hm; cases hm)
      | (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 100000 in
/-- **NoUnnamedAddrObs for `g8_callee_store.ll`**: no `unnamed_addr` global or definition. -/
theorem noUnnamedAddrObs_cs : NoUnnamedAddrObs csP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_cs]; decide +kernel)
    (by rw [lower_cs]; decide +kernel)

set_option maxRecDepth 100000 in
theorem modF4_cs : Equiv.Ops.MemInvInitF4.ModF4 (lower csP) csM where
  globals := by rw [lower_cs]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_cs]; decide +kernel
  nodup := by rw [lower_cs]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `g8_callee_store.ll`** (no run invariant needed): no
global, and the addresses of `@put` and `@main` are below `lowBound`. As
`RunHypG7rtF6.notBadPlaceInit_g7`, over two definitions, by `NotBadPlaceInitGen.notBadPlaceInit_gen`. -/
theorem notBadPlaceInit_cs (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower csP) F s0 a) : ¬ BadPlaceInit (lower csP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_cs (by rw [lower_cs]; decide +kernel)
    (by rw [lower_cs]; decide +kernel) _ csMainDf rfl
    (by rw [lower_cs, cs_facts.1]; simp)
    cs_facts.2.2.2.2.2.2.2.1
    (by have := lowBound_cs; unfold argvLow; omega)
    (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil (by rw [lower_cs, cs_facts.2.1])) F s0 a hP

/-! ## F4's clauses (`RunHypF4At`), per position -/

/-- `g8_callee_store.ll` has no global, so the global overlay of the log adds nothing. -/
theorem logG_cs (x : VPos) (aid : N) : GlueF4.logG (lower csP) x aid = x.log aid := by
  unfold GlueF4.logG GlueF4.globalLogE
  rw [lower_cs, cs_facts.2.1]
  simp

/-- An `alloca` of at most 8 bytes at alignment 4 or 8, under keys below `B ≤ 2^20`, is within
F3's budget (`AllocOk`). As `RunHypG7rtF6.allocOk_g7`. -/
theorem allocOk_cs {σ : state} {B : Nat} (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 20)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (al req : Nat) (hal : al = 4 ∨ al = 8)
    (hreq : req ≤ 8) : AllocOk (vlive σ) req al (nextAddr σ al) := by
  have hv : vlive σ < B := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  rcases hal with rfl | rfl <;> omega

/-- The access through `%s` (`store ptr %p, ptr %s` in `@put` or `load ptr, ptr %s` in `@main`) is
in range and aligned. As `RunHypG7rtF6.access_s_ok`. -/
theorem access_s_ok {F : FTab} {y : VPos} {as : Z} {aid : N}
    (hA : headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, locE sId))
    (hl : Maps.lookup sId (locals y.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))))
    (hlog : y.log aid = some ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT,
      declAlign ptrT [al8]⟩)
    (h0 : 0 ≤ as.toInt) (hhi : as.toInt + 8 ≤ 2 ^ 64) :
    ¬ BadAccess F y ∧ ¬ BadAlign F y := by
  have hss8 : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat : Int) = 8 := by
    decide +kernel
  exact F6RunHypInstF4.access_ok_so (F := F) (al := al8) hA (evalTo_local hl) hlog h0
    (by rw [hss8]; exact hhi) (by decide +kernel)

set_option maxRecDepth 10000 in
/-- **F4's clause 1 (`RunHypF3.Bad` over `withLogG`), per position**: the two `alloca`s are within
the budget; the `store` and the `load` through `%s` are in range and aligned; no `getelementptr`. -/
theorem not_bad_cs {F : FTab} {x : VPos} (hx : G8csFacts x) :
    ¬ Bad F (GlueF4.withLogG (lower csP) x) := by
  have hyl : ∀ aid, (GlueF4.withLogG (lower csP) x).log aid = x.log aid := logG_cs x
  have hy : (GlueF4.withLogG (lower csP) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower csP) x).st = x.st := rfl
  obtain ⟨hS, hK, -, hs, -⟩ := hx
  generalize GlueF4.withLogG (lower csP) x = y at hyl hy hys ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  have hop : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → headAccess y = none →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hA hg hal => F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hc hg) (not_badAlign_of_none hA) (not_badBound_of_head hc hal)
  have hs' : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c →
      headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, locE sId) →
      (x.top.code = csPutB0.blk_code.drop 1 ∨ x.top.code = csMainB0.blk_code.drop 4) →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y := by
    intro i c hc hA hk hg hal
    obtain ⟨as, aid, hl, -, hlog, h0, hhi⟩ := hs hk
    obtain ⟨hA', hL⟩ := access_s_ok (F := F) hA (by rw [hys]; exact hl) (by rw [hyl]; exact hlog) h0 hhi
    exact F6RunHypInstF4.not_bad_of hA' (not_badInbounds_of_head hc hg) hL (not_badBound_of_head hc hal)
  rcases cs_heads hS with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ <;> rw [← hyc] at h
  · exact F6RunHypInstF4.not_bad_nil h
  · -- `%a = alloca i32, align 4`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (.inl hk)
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
  · -- `%s = alloca ptr, align 8`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (.inr hk)
    have hA := headAccess_none_of_alloca h
    refine F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head h (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
    rintro ⟨id, t, anns, md, c', n, h', hn, hno⟩
    rw [h] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    exact hno (allocOk_cs hB1 hB2 hKB 8 8 (.inr rfl) (by decide))
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- the call of `@put`: not a memory intrinsic, accesses nothing
    exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- `%q = load ptr, ptr %s, align 8`
    exact hs' h (by unfold headAccess; rw [h]) (.inr hk)
      (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- `store ptr %p, ptr %s, align 8` in `@put`
    exact hs' h (by unfold headAccess; rw [h]) (.inl hk)
      (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)

/-- **F4's clause 2 (`BadConstWrite`)**: no global. -/
theorem not_badConstWrite_cs (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower csP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [lower_cs, cs_facts.2.1] at hg
  simp at hg

set_option maxRecDepth 10000 in
/-- **F4's clause 3 (`BadBoundMalloc`)**: the only call is of `@put`, with two arguments. -/
theorem not_badBoundMalloc_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hm, -⟩
  rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals first
    | (rw [headMalloc_callPut h] at hm; cases hm)
    | (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 10000 in
/-- **F4's clause 4 (`BadPutsByte`)**: the only call has two arguments, where `puts` takes one. -/
theorem not_badPutsByte_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ GlueF4.BadPutsByte F x := by
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c', fv, sp, j, d, hc, -⟩
  rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals (rw [h] at hc; simp [callPut] at hc)

set_option maxRecDepth 10000 in
/-- **F4's clause 5 (`BadIntrAccess`)**: the only call is of `@put`, not a memory intrinsic. -/
theorem not_badIntrAccess_cs {F : FTab} {x : VPos} (hx : G8csFacts x) :
    ¬ GlueF4.BadIntrAccess (lower csP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals first
    | (rw [headMemIntr_callPut h] at hm; cases hm)
    | (unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 10000 in
/-- **F4's clause 6 (`BadFree`)**: the only call is of `@put`, with two arguments. -/
theorem not_badFree_cs {F : FTab} {x : VPos} (hx : G8csFacts x) : ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hm, -⟩
  rcases cs_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩
  all_goals first
    | (rw [headFree_callPut h] at hm; cases hm)
    | (unfold GlueF4.headFree at hm; rw [h] at hm; cases hm)

/-! ## Assembly -/

/-- **`RunHypF4At (Reach6 csP)` from `G8csFacts`** at every reached position: F4's six clauses. -/
theorem runHypF4At_g8cs_of (hI : ∀ F x, Reach6 csP F x → G8csFacts x) :
    FnF4.RunHypF4At (Equiv.Corr.lower csP) (Reach6 csP) :=
  ⟨fun F x hR => not_bad_cs (hI F x hR), fun F x _ => not_badConstWrite_cs F x,
    fun F x hR => not_badBoundMalloc_cs (hI F x hR), fun F x hR => not_badPutsByte_cs (hI F x hR),
    fun F x hR => not_badIntrAccess_cs (hI F x hR), fun F x hR => not_badFree_cs (hI F x hR)⟩

/-- **`RunHypF6 csP` from the per-position facts**: all eight conjuncts (F4's part, F6's six
clauses and clause 7, `NoInboundsWild`). -/
theorem runHypF6_g8cs_of (hI : ∀ F x, Reach6 csP F x → G8csFacts x) : RunHypF6 csP :=
  ⟨runHypF4At_g8cs_of hI,
    ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_cs F s0 a hP,
      fun F x hR => notBadPlace_cs (hI F x hR)⟩,
    fun F x hR => storeInRange_cs (hI F x hR),
    fun F x hR => not_badWild_cs (hI F x hR),
    noUnnamedAddrObs_cs,
    fun F x hR => not_badDangling_cs (hI F x hR),
    fun F x hR => not_badPtrMix_cs (hI F x hR),
    fun F x hR => not_badInboundsWild_cs (hI F x hR)⟩

/-- **`RunHypF6 csP` from the state facts alone**: the shape is `cs_shape` (`twoFrame_reach`). -/
theorem runHypF6_g8cs_of_state (hS : ∀ F x, Reach6 csP F x → G8csState x) : RunHypF6 csP :=
  runHypF6_g8cs_of fun F x hR => ⟨g8csShape_of_reach hR, hS F x hR⟩

end clauses

end corpus
end Equiv.Whole.RunHypG8csF6
