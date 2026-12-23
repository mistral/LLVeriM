import Equiv.Whole.F6PtrMixRun
import Equiv.Whole.RelF3Lock
import Equiv.Whole.RunHypF3NoMem

/-!
# Two-frame reach for F6

`TwoFrameInv M G x`: either `x` has no caller and its frame satisfies `M`, or it has exactly one
caller `cl` that resumes right after a call instruction of an `M` frame `fr0`, and its own frame
satisfies `G`. `M`, `G` are frame predicates (code shape); facts about the state at a position stay
with the RunHyp builder (e.g. `RunHypTplF6.TInv`'s `I b k`, and `G8State`).

- `twoFrame_reach`: every `Reach6` position is a two-frame position, given `TwoFrameHyp` (`M`, `G`
  closed under their instructions and jumps, a call from `M` enters a `G` frame, `G` calls no
  defined function) and `@main`'s entry frames in `M`.
- `InDef df fr`: `fr` runs a suffix of one of `df`'s blocks, in `df`'s block map.
- On `fixtures/f6-badwild-footprint/g8_ret.ll` (`@main` calls `@g(i64 %x)`, which
  returns `inttoptr %x`):
  - `g8ret_twoFrame` (`M = InDef mainDf`, `G = InDef gDf`) and `g8ret_shape` (the top frame's code is
    `[]`, a drop of `@main`'s entry block, or a drop of `@g`'s block);
  - `g8ret_resume_pc`: a caller always resumes at `%y = ptrtoint`, `mainB0.blk_code.drop 3`.
- Rule 6: `g8_resume_reached` runs Vellvm's g8_ret from `@main`'s entry through the `alloca`, the
  `ptrtoint`, the call of `@g`, `@g`'s `inttoptr` and `ret`, to the resume at `%y`, where `%x = i`
  and `%p = (A, none)` with `A` the unsigned value of `i`. `g8ret_rule6` puts both disjuncts of
  `TwoFrameInv` on that run.
- Mutations: `g8ret_not_late_resume` (a caller resuming one instruction late, at the `icmp`) and
  `g8ret_not_main_callee` (a callee frame running `@main`'s entry block) are not reached.

All proofs use only the three standard axioms (propext, Classical.choice, Quot.sound).
-/

namespace Equiv.Whole.ReachTwoFrameF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.GlueF4 (GenvPin NoLibHead LibCallStep libIntr? libIO?)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The invariant -/

/-- **The two-frame invariant.** -/
def TwoFrameInv (M G : VFrm → Prop) (x : VPos) : Prop :=
  (x.callers = [] ∧ M x.top) ∨
  (∃ (cl : VCaller) (fr0 : VFrm) (id : instr_id) (dt : dtyp) (f : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)),
    x.callers = [cl] ∧ M fr0 ∧
    fr0.code = ((id, INSTR_Call (dt, f) args anns obs), md) :: cl.frm.code ∧
    cl.frm = { fr0 with code := cl.frm.code } ∧ cl.kV = Equiv.Sim.Call.callPost id dt anns md ∧
    G x.top)

/-- The closure hypotheses of `twoFrame_step`. -/
structure TwoFrameHyp (q : mcfg dtyp) (M G : VFrm → Prop) : Prop where
  /-- `M` is closed under running its head instruction. -/
  mDrop : ∀ (fr : VFrm) (i : VInstrT) (c : code dtyp), M fr → fr.code = i :: c → M { fr with code := c }
  /-- `M` is closed under its jumps. -/
  mJump : ∀ (fr : VFrm) (tgt : block_id) (b : block dtyp), M fr → fr.code = [] →
    RM.find tgt fr.bmap = some b → M ⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩
  /-- `G` is closed under running its head instruction. -/
  gDrop : ∀ (fr : VFrm) (i : VInstrT) (c : code dtyp), G fr → fr.code = i :: c → G { fr with code := c }
  /-- `G` is closed under its jumps. -/
  gJump : ∀ (fr : VFrm) (tgt : block_id) (b : block dtyp), G fr → fr.code = [] →
    RM.find tgt fr.bmap = some b → G ⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩
  /-- A defined function called from an `M` frame starts in a `G` frame. -/
  call : ∀ (fr : VFrm) (id : instr_id) (dt : dtyp) (dfg : definition dtyp (cfg dtyp))
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)) (c : code dtyp) (b0 : block dtyp)
      (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr), M fr →
    fr.code = ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) args anns obs), md) :: c →
    dfg ∈ q.m_definitions → RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
    G (entryFrm dfg b0 va)
  /-- A `G` frame calls no defined function. -/
  gNoCall : ∀ (fr : VFrm) (i : VInstrT) (c : code dtyp), G fr → fr.code = i :: c → isCall i = true →
    libIntr? i = none → libIO? q i = false → False

theorem twoFrame_drop {M G : VFrm → Prop} {q : mcfg dtyp} (H : TwoFrameHyp q M G) {fr : VFrm}
    {cs : List VCaller} {s s' : FusedS} {log log' : N → Option LogE} {i : VInstrT} {c : code dtyp}
    (hx : TwoFrameInv M G ⟨fr, cs, s, log⟩) (hc : fr.code = i :: c) :
    TwoFrameInv M G ⟨{ fr with code := c }, cs, s', log'⟩ := by
  rcases hx with ⟨hcs, hM⟩ | ⟨cl, fr0, id, dt, f, args, anns, obs, md, hcs, h1, h2, h3, h4, hG⟩
  · exact .inl ⟨hcs, H.mDrop fr i c hM hc⟩
  · exact .inr ⟨cl, fr0, id, dt, f, args, anns, obs, md, hcs, h1, h2, h3, h4, H.gDrop fr i c hG hc⟩

theorem twoFrame_jump {M G : VFrm → Prop} {q : mcfg dtyp} (H : TwoFrameHyp q M G) {fr : VFrm}
    {cs : List VCaller} {s s' : FusedS} {log : N → Option LogE} {tgt : block_id} {b : block dtyp}
    (hx : TwoFrameInv M G ⟨fr, cs, s, log⟩) (hc : fr.code = []) (hb : RM.find tgt fr.bmap = some b) :
    TwoFrameInv M G ⟨⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩, cs, s', log⟩ := by
  rcases hx with ⟨hcs, hM⟩ | ⟨cl, fr0, id, dt, f, args, anns, obs, md, hcs, h1, h2, h3, h4, hG⟩
  · exact .inl ⟨hcs, H.mJump fr tgt b hM hc hb⟩
  · exact .inr ⟨cl, fr0, id, dt, f, args, anns, obs, md, hcs, h1, h2, h3, h4, H.gJump fr tgt b hG hc hb⟩

/-- **One F6 step keeps the two-frame invariant.** -/
theorem twoFrame_step {M G : VFrm → Prop} {q : mcfg dtyp} {F : FTab} (H : TwoFrameHyp q M G)
    {x y : VPos} (hx : TwoFrameInv M G x) (h : VStep6 q F x y) : TwoFrameInv M G y := by
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, hnl, hpin⟩ | ⟨hl, -⟩
  · cases hv with
    | instr fr i c cs s s' log log' hc _ _ _ => exact twoFrame_drop H hx hc
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi =>
      obtain ⟨id, dt', argsE, anns, obs, md, dvs, dfg', b0', hi', hdm, hb0, -, hy⟩ := hpin i c hc hi
      rw [hy]
      rcases hx with ⟨hcs, hM⟩ | ⟨cl, fr0, -, -, -, -, -, -, -, hcs, -, -, -, -, hG⟩
      · subst hi'
        simp only at hcs; subst hcs
        refine .inr ⟨_, fr, id, dt', _, argsE, anns, obs, md, rfl, hM, hc, rfl, rfl, ?_⟩
        exact H.call fr id dt' dfg' argsE anns obs md c b0' _ hM hc hdm hb0
      · obtain ⟨h1, h2⟩ := hnl i c hc
        exact (H.gNoCall fr i c hG hc hi h1 h2).elim
    | jump fr cs s s' s'' log tgt b hc _ hb _ => exact twoFrame_jump H hx hc hb
    | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
      rcases hx with ⟨hcs, -⟩ | ⟨cl, fr0, id, dt, f, args, anns, obs, md, hcs, hM, h2, h3, -, -⟩
      · cases hcs
      · simp only [List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        refine .inl ⟨rfl, ?_⟩
        show M c.frm
        rw [h3]; exact H.mDrop fr0 _ _ hM h2
  · cases hl with
    | intr fr i c cs s s' log log' n hc _ _ _ => exact twoFrame_drop H hx hc
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ _ _ _ => exact twoFrame_drop H hx hc

theorem twoFrame_steps {M G : VFrm → Prop} {q : mcfg dtyp} {F : FTab} (H : TwoFrameHyp q M G)
    {x y : VPos} (hx : TwoFrameInv M G x) (h : VSteps6 q F x y) : TwoFrameInv M G y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (twoFrame_step H hx h1)

/-- **Every reached position of `p` is a two-frame position**, when `@main`'s entry frames are `M`
frames. -/
theorem twoFrame_reach {p : Equiv.Fragment.Prog} {M G : VFrm → Prop} (H : TwoFrameHyp (lower p) M G)
    (hentry : ∀ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr),
      df ∈ (lower p).m_definitions → dc_name (df_prototype df) = Name (string.ofString "main") →
      RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 → M (entryFrm df b0 va))
    {F : FTab} {x : VPos} (h : Reach6 p F x) : TwoFrameInv M G x := by
  obtain ⟨fv, a, s0, x0, -, ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb, -, -, -, rfl⟩, hs, -⟩ := h
  exact twoFrame_steps H (.inl ⟨rfl, hentry df b0 _ hdf hn hb⟩) hs

/-! ## Frames of one definition -/

/-- `fr` runs a suffix of one of `df`'s blocks, in `df`'s block map. -/
def InDef (df : definition dtyp (cfg dtyp)) (fr : VFrm) : Prop :=
  fr.bmap = ocfg_map (blks (df_instrs df)) ∧
    ∃ b ∈ blks (df_instrs df), fr.code <:+ b.blk_code ∧ fr.term = b.blk_term

theorem InDef.drop {df : definition dtyp (cfg dtyp)} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    (h : InDef df fr) (hc : fr.code = i :: c) : InDef df { fr with code := c } := by
  obtain ⟨hm, b, hb, hs, ht⟩ := h
  refine ⟨hm, b, hb, ?_, ht⟩
  show c <:+ b.blk_code
  rw [hc] at hs; exact (List.suffix_cons i c).trans hs

theorem InDef.jump {df : definition dtyp (cfg dtyp)} {fr : VFrm} {tgt : block_id} {b : block dtyp}
    (h : InDef df fr) (hb : RM.find tgt fr.bmap = some b) :
    InDef df ⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩ := by
  obtain ⟨hm, -⟩ := h
  rw [hm] at hb
  exact ⟨hm, b, Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb, List.suffix_refl _, rfl⟩

theorem InDef.entry {df : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    (hb : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) : InDef df (entryFrm df b0 va) :=
  ⟨rfl, b0, Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb, List.suffix_refl _, rfl⟩

/-! ## `fixtures/f6-badwild-footprint/g8_ret.ll` -/

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I

def g8retP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6-badwild-footprint/g8_ret.v.ast"
def g8retV : VProg := vellvm_prog% "fixtures/f6-badwild-footprint/g8_ret.v.ast"
def g8retM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6-badwild-footprint/g8_ret.ll"
theorem inF6_g8ret : Equiv.Fragment.InF6 g8retP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_g8ret : lower g8retP = g8retV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "g")) (callee_attrs g8retP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs g8retP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs g8retP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, g8retP, g8retV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

theorem corrP_g8ret : CorrP g8retP g8retM :=
  ⟨lower_g8ret ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

section facts
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (pId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

abbrev aId : raw_id := Name (string% "a")
abbrev cId : raw_id := Name (string% "c")
abbrev gName : raw_id := Name (string% "g")

def gDf : definition dtyp (cfg dtyp) := g8retV.m_definitions[0]!
def mainDf : definition dtyp (cfg dtyp) := g8retV.m_definitions[1]!
def gB0 : block dtyp := (blks (df_instrs gDf))[0]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!
def yesB : block dtyp := (blks (df_instrs mainDf))[1]!
def noB : block dtyp := (blks (df_instrs mainDf))[2]!

/-- The call of `@g` in `@main`. -/
abbrev callG (md : List (metadata dtyp)) : VInstrT :=
  ((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global gName)) [((i64, locE xId), [])] [] []), md)

set_option maxRecDepth 10000 in
theorem g8_facts : g8retV.m_definitions = [gDf, mainDf] ∧ g8retV.m_globals = [] ∧
    g8retV.m_declarations = [] ∧
    RM.find (init (df_instrs gDf)) (ocfg_map (blks (df_instrs gDf))) = some gB0 ∧
    RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    df_args mainDf = [] ∧ dc_name (df_prototype gDf) = gName ∧
    dc_name (df_prototype mainDf) = Name (string.ofString "main") ∧
    blks (df_instrs gDf) = [gB0] ∧ blks (df_instrs mainDf) = [mainB0, yesB, noB] ∧
    yesB.blk_code = [] ∧ noB.blk_code = [] ∧
    (∃ mdI mdT, gB0.blk_code =
      [((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), mdI)] ∧
      gB0.blk_term = ((IVoid 0, TERM_Ret (ptrT, locE pId)), mdT)) ∧
    ∃ m1 m2 mdC m4 m5, metadata_range mdC = none ∧ mainB0.blk_code =
      [((IId aId, INSTR_Alloca i32 [al4]), m1),
       ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m2),
       callG mdC,
       ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE pId) i64)), m4),
       ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m5)] :=
  ⟨by unfold gDf mainDf g8retV; rfl, rfl, rfl, rfl, rfl, by unfold mainDf g8retV; rfl,
    by unfold gDf g8retV; rfl, by rw [Equiv.Sim.VMainF1.main_str]; unfold mainDf g8retV; rfl,
    by unfold gB0 gDf g8retV; rfl, by unfold mainB0 yesB noB mainDf g8retV; rfl, rfl, rfl,
    ⟨_, _, rfl, rfl⟩, _, _, _, _, _, by decide, rfl⟩

/-! ## g8_ret is a two-frame program -/

theorem inDef_mem {df : definition dtyp (cfg dtyp)} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    (h : InDef df fr) (hc : fr.code = i :: c) : ∃ b ∈ blks (df_instrs df), i ∈ b.blk_code := by
  obtain ⟨-, b, hb, hs, -⟩ := h
  rw [hc] at hs
  exact ⟨b, hb, hs.subset (List.mem_cons_self ..)⟩

theorem inDef_drop {df : definition dtyp (cfg dtyp)} {fr : VFrm} (h : InDef df fr) :
    ∃ b ∈ blks (df_instrs df), ∃ k, fr.code = b.blk_code.drop k := by
  obtain ⟨-, b, hb, hs, -⟩ := h
  exact ⟨b, hb, _, List.suffix_iff_eq_drop.mp hs⟩

theorem gName_ne_main : gName ≠ Name (string.ofString "main") := by decide +kernel

/-- The only call of `@main` names `@g`. -/
theorem main_call_g {i : VInstrT} {id : instr_id} {dt : dtyp} {n : raw_id}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    (hi : i = ((id, INSTR_Call (dt, EXP_Ident (ID_Global n)) args anns obs), md))
    (h : ∃ b ∈ blks (df_instrs mainDf), i ∈ b.blk_code) : n = gName := by
  obtain ⟨b, hb, hi'⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, hy, hn, -, m1, m2, mdC, m4, m5, -, hm⟩ := g8_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · rw [hm] at hi'; subst hi
    simp [callG] at hi'
    exact hi'.1.2.1.2
  · rw [hy] at hi'; cases hi'
  · rw [hn] at hi'; cases hi'

/-- `@g`'s code has no call. -/
theorem g_noCall {i : VInstrT} (h : ∃ b ∈ blks (df_instrs gDf), i ∈ b.blk_code) : isCall i = false := by
  obtain ⟨b, hb, hi⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, hbl, -, -, -, ⟨mdI, mdT, hg, -⟩, -⟩ := g8_facts
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; rw [hg] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi; rfl

/-- **The closure hypotheses at g8_ret**: `@main`'s frames call only `@g`, whose frames call
nothing. -/
theorem g8_hyp : TwoFrameHyp (lower g8retP) (InDef mainDf) (InDef gDf) where
  mDrop _ _ _ h hc := h.drop hc
  mJump _ _ _ h _ hb := h.jump hb
  gDrop _ _ _ h hc := h.drop hc
  gJump _ _ _ h _ hb := h.jump hb
  call fr id dt dfg args anns obs md c b0 va hM hc hdm hb0 := by
    have hn := main_call_g rfl (inDef_mem hM hc)
    obtain ⟨hdefs, -⟩ := g8_facts
    rw [lower_g8ret, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl
    · exact InDef.entry hb0 va
    · obtain ⟨-, -, -, -, -, -, -, hmain, -⟩ := g8_facts
      exact absurd (hn ▸ hmain) gName_ne_main
  gNoCall fr i c hG hc hcall _ _ := by
    rw [g_noCall (inDef_mem hG hc)] at hcall; cases hcall

theorem g8_entry (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hdf : df ∈ (lower g8retP).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    InDef mainDf (entryFrm df b0 va) := by
  obtain ⟨hdefs, -, -, -, -, -, hg, -⟩ := g8_facts
  rw [lower_g8ret, hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl
  · exact absurd (hg ▸ hn) gName_ne_main
  · exact InDef.entry hb va

/-- **Every reached position of g8_ret is a two-frame position**: `@main` alone, or `@g` called
from `@main`'s call. -/
theorem g8ret_twoFrame {F : FTab} {x : VPos} (h : Reach6 g8retP F x) :
    TwoFrameInv (InDef mainDf) (InDef gDf) x :=
  twoFrame_reach g8_hyp g8_entry h

/-- **The code shape at g8_ret** (`G8Shape`): every reached top frame runs a
suffix of `@main`'s entry block or of `@g`'s block, or is at a terminator. -/
theorem g8ret_shape {F : FTab} {x : VPos} (h : Reach6 g8retP F x) :
    x.top.code = [] ∨ (∃ k, x.top.code = mainB0.blk_code.drop k) ∨
      ∃ k, x.top.code = gB0.blk_code.drop k := by
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hy, hn, -⟩ := g8_facts
  have htop : InDef mainDf x.top ∨ InDef gDf x.top := by
    rcases g8ret_twoFrame h with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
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

/-! ## The two-frame run of g8_ret (rule 6) -/

section run
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (pId vstep6_instr Reach6.steps ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId allocSt alloca_reach)

set_option maxRecDepth 100000 in
theorem modF4_g8ret : Equiv.Ops.MemInvInitF4.ModF4 (lower g8retP) g8retM where
  globals := by rw [lower_g8ret]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_g8ret]; decide +kernel
  nodup := by rw [lower_g8ret]; decide +kernel
  noKernel := by decide +kernel

theorem g8_gargs : df_args gDf = [xId] := by unfold gDf g8retV; rfl

theorem hint_g : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "g") = none := by
  decide +kernel

theorem hni_g : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (.EXP_Ident (.ID_Global gName) : exp dtyp) = none := by decide +kernel

set_option maxRecDepth 100000 in
/-- `@main`'s entry of g8_ret is reached, with `@g` bound in the global environment. -/
theorem g8_main_entry : ∃ F x fv, Reach6 g8retP F x ∧ x.callers = [] ∧ x.top.code = mainB0.blk_code ∧
    x.top.term = mainB0.blk_term ∧ Maps.lookup gName (globals x.st) = some fv ∧
    Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function gDf) := by
  obtain ⟨hdf, hgl, -, -, hfM, hargs, hnG, hnM, -⟩ := g8_facts
  have hM := modF4_g8ret
  have hba : mcfg_block_addresses (lower g8retP) = [] := by rw [lower_g8ret]; decide +kernel
  have hmain : mainDf ∈ (lower g8retP).m_definitions := by rw [lower_g8ret, hdf]; simp
  have hgmem : gDf ∈ (lower g8retP).m_definitions := by rw [lower_g8ret, hdf]; simp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [g8retP] []) (lower g8retP) mainDf rfl hba
      hM.nodup (by rw [lower_g8ret]; decide +kernel) (by rw [lower_g8ret, hgl]; decide)
      (by rw [lower_g8ret, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨fvg, hfvg, hlkg⟩ := htab_ gDf hgmem
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV g8retP = interpreter [string.ofString "todo"] (link_all [g8retP] []) :=
    congrArg (fun a => interpreter [a] (link_all [g8retP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args mainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm mainDf mainB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower g8retP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨mainDf, mainB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower g8retP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 g8retP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, fvg, hR, rfl, rfl, rfl, by rw [← hnG]; exact hfvg, hlkg⟩

set_option maxRecDepth 100000 in
/-- **g8_ret's two-frame run is reached** (rule 6 for `g8ret_twoFrame`). Vellvm's run of g8_ret
reaches `@g`'s `ret ptr %p` with one caller (`xg`), and, after the return, `@main`'s resume at
`%y = ptrtoint ptr %p to i64` with no caller (`x`). There `%x` is the integer `i` of `%a`'s
address and `%p` is the wildcard pointer `(A, none)` built from it by `@g`'s `inttoptr`. -/
theorem g8_resume_reached : ∃ (F : FTab) (xg x : VPos) (A : Z) (i : _),
    Reach6 g8retP F xg ∧ xg.callers.length = 1 ∧ xg.top.code = [] ∧ xg.top.term = gB0.blk_term ∧
    Reach6 g8retP F x ∧ x.callers = [] ∧ x.top.code = mainB0.blk_code.drop 3 ∧
    x.top.term = mainB0.blk_term ∧
    Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)) ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    A = dvalue_base_int_unsigned (DVALUE_I 64 i) := by
  obtain ⟨hdf, -, hdecl, hfG, -, -, hnG, -, -, -, -, -, ⟨mdI, mdT, hgc, hgt⟩, m1, m2, mdC, m4, m5, hmdC,
    hmc⟩ := g8_facts
  obtain ⟨F, x, fv, hR, hcs, hx, hxt, hfv, hlk⟩ := g8_main_entry
  have hgmem : gDf ∈ (lower g8retP).m_definitions := by rw [lower_g8ret, hdf]; simp
  have hdecl' : (lower g8retP).m_declarations = [] := by rw [lower_g8ret]; exact hdecl
  rw [hmc] at hx
  -- `%a = alloca i32`
  obtain ⟨l1, hR1⟩ := alloca_reach hR aId i32 [al4] 4 m1 _ hx rfl rfl rfl
  have hg1 : globals (allocSt x.st aId i32 4) = globals x.st := rfl
  obtain ⟨a, hla⟩ : ∃ a, Maps.lookup aId (locals (allocSt x.st aId i32 4)) =
      some (DVALUE_Base (DVALUE_Pointer a)) := ⟨_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩
  generalize hst1 : allocSt x.st aId i32 4 = st1 at hR1 hla hg1
  -- `%x = ptrtoint ptr %a to i64`
  obtain ⟨i, r2⟩ := ptrtoint_local_step F xId aId m2 x.top.va st1 a hla
  let s2 := withLocals st1 (Maps.add xId (DVALUE_Base (DVALUE_I 64 i)) (locals st1))
  let cR : code dtyp :=
    [((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE pId) i64)), m4),
     ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m5)]
  let x2 : VPos := ⟨{ x.top with code := callG mdC :: cR }, x.callers, s2, l1⟩
  have hR2 : Reach6 g8retP F x2 :=
    Reach6.steps hR1 (.step (vstep6_instr (q := lower g8retP) _ _ _ x.callers st1 s2 l1 l1 rfl rfl r2 rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `%p = call ptr @g(i64 %x)`
  let args : List ((dtyp × exp dtyp) × List param_attr) := [((i64, locE xId), [])]
  let dvs : List dvalue := [DVALUE_Base (DVALUE_I 64 i)]
  have hdvs : args.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (locals x2.st) (some p.1.1) p.1.2) = some dvs := by
    simp [args, dvs, x2, s2, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
      Equiv.Sim.RMLaw.lookup_add_eq]
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower g8retP) F x2 (IId pId) ptrT args [] mdC cR gDf gB0
    (string% "g") fv dvs rfl hnG hint_g rfl rfl hdvs (by show Maps.lookup gName (globals st1) = _; rw [hg1]; exact hfv)
    hlk hgmem hfG
  have st0 := (⟨.inl ⟨hc.1, fun i c h => by
      injection h with h1; subst h1; exact ⟨hni_g, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower g8retP) F x2 _)
  let caller : VCaller := ⟨{ x2.top with code := cR }, Equiv.Sim.Call.callPost (IId pId) ptrT [] mdC, s2⟩
  let fr1 := entryFrm gDf gB0 (some (callVa s2))
  let sg := callSt s2 gDf (Equiv.Sim.Call.callArgs args dvs)
  -- `%p = inttoptr i64 %x to ptr` in `@g`
  have hxg : atomVal (locals sg) (some i64) (locE xId) = some (DVALUE_Base (DVALUE_I 64 i)) := by
    show Maps.lookup xId (argFrame gDf _).stack_vars = _
    simp [argFrame, g8_gargs, Equiv.Sim.Call.callArgs, args, dvs, Equiv.Sim.RMLaw.lookup_add_eq]
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (A, none))
  let sg' := withLocals sg (Maps.add pId pv (locals sg))
  have st1 := vstep6_instr (q := lower g8retP) fr1 _ [] (caller :: x.callers) sg sg' l1 l1
    (by show gB0.blk_code = _; rw [hgc]) rfl (inttoptr_step F pId (locE xId) mdI fr1.va sg i hxg) rfl
    ⟨rfl, rfl⟩ rfl
  let xg : VPos := ⟨{ fr1 with code := [] }, caller :: x.callers, sg', l1⟩
  have hRg : Reach6 g8retP F xg := Reach6.steps hR2 (.step st0 (.step st1 (.refl _)))
  -- `ret ptr %p` back into `@main`
  have hlp : Maps.lookup pId (locals sg') = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let s3 := Equiv.Sim.Call.callWrite (IId pId) pv (retSt s2 sg' initial_frame)
  have hret : RunsTo F (denote_terminator xg.top.term) sg' (.inr pv) sg' := by
    intro T O r _ k
    rw [show xg.top.term = gB0.blk_term from rfl, hgt]
    exact VRun_term_ret r _ _ _ _ k sg' pv hlp
  have hfr : sg'.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc caller.st.1.state_memory_stack.Memory_stack_frame_stack initial_frame := rfl
  have hk : RunsTo F (caller.kV (.inr pv)) (retSt caller.st sg' initial_frame) () s3 := by
    intro T O r _ k
    exact Equiv.Sim.Call.VRun_call_post r (IId pId) ptrT [] mdC rfl rfl hmdC k (retSt s2 sg' initial_frame) pv
  have st3 : VStep6 (lower g8retP) F xg ⟨caller.frm, x.callers, s3, l1⟩ := by
    refine ⟨.inl ⟨VStep.ret _ caller x.callers sg' sg' s3 l1 pv initial_frame rfl hret hfr hk, ?_, ?_⟩, rfl⟩
    · intro i c h; cases h
    · intro i c h; cases h
  have hR3 : Reach6 g8retP F ⟨caller.frm, x.callers, s3, l1⟩ := Reach6.steps hRg (.step st3 (.refl _))
  refine ⟨F, xg, _, A, i, hRg, by simp [xg, hcs], rfl, by show gB0.blk_term = _; rfl, hR3, hcs,
    by show cR = _; rw [hmc]; rfl, hxt, ?_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl⟩
  show Maps.lookup xId (Maps.add pId pv (locals s2)) = _
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
  exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-! ## The resume pc and the callee (mutations) -/

/-- **The resume pc**: whenever g8_ret has a caller, the caller resumes right after `@main`'s call,
at `%y = ptrtoint`. -/
theorem g8ret_resume_pc {F : FTab} {x : VPos} {cl : VCaller} (h : Reach6 g8retP F x)
    (hcl : x.callers = [cl]) : cl.frm.code = mainB0.blk_code.drop 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, hy, hn, -, m1, m2, mdC, m4, m5, -, hm⟩ := g8_facts
  rcases g8ret_twoFrame h with ⟨hcs, -⟩ | ⟨cl', fr0, id, dt, f, args, anns, obs, md, hcs, hM, h2, -, -, -⟩
  · rw [hcs] at hcl; cases hcl
  · rw [hcs] at hcl
    simp only [List.cons.injEq, and_true] at hcl
    subst hcl
    obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
    rw [hbl] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [h2] at hk
    rcases hb with rfl | rfl | rfl
    · rw [hm] at hk ⊢
      rcases k with _ | _ | _ | _ | _ | k <;> simp [callG] at hk ⊢
      · exact hk.2
    · rw [hy, List.drop_nil] at hk; cases hk
    · rw [hn, List.drop_nil] at hk; cases hk

/-- **Mutation (a), a wrong resume pc**: no reached position of g8_ret has a caller that resumes
after `%y = ptrtoint` (one instruction late). -/
theorem g8ret_not_late_resume {F : FTab} {x : VPos} {cl : VCaller} (hcl : x.callers = [cl])
    (hpc : cl.frm.code = mainB0.blk_code.drop 4) : ¬ Reach6 g8retP F x := by
  intro h
  have h3 := g8ret_resume_pc h hcl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, mdC, m4, m5, -, hm⟩ := g8_facts
  rw [hpc, hm] at h3
  simp at h3

/-- **Mutation (b), a mismatched callee**: no reached position of g8_ret runs `@main`'s entry
block in the callee frame (a call that entered `@main` again, not `@g`). -/
theorem g8ret_not_main_callee {F : FTab} {x : VPos} {cl : VCaller} (hcl : x.callers = [cl])
    (hc : x.top.code = mainB0.blk_code) : ¬ Reach6 g8retP F x := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, hgb, -, -, -, ⟨mdI, mdT, hg, -⟩, m1, m2, mdC, m4, m5, -, hm⟩ := g8_facts
  rcases g8ret_twoFrame h with ⟨hcs, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
  · rw [hcs] at hcl; cases hcl
  · obtain ⟨-, b, hb, hs, -⟩ := hG
    rw [hgb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    have hl := hs.length_le
    rw [hc, hm, hg] at hl
    simp at hl

/-- **Rule 6 for `g8ret_twoFrame`**: both disjuncts of `TwoFrameInv` are inhabited on Vellvm's run
of g8_ret. `@g`'s frame at its `ret` has the caller that resumes at `%y` (the second disjunct), and
the resume itself is a one-frame `@main` position (the first disjunct). -/
theorem g8ret_rule6 : ∃ (F : FTab) (xg x : VPos) (cl : VCaller),
    Reach6 g8retP F xg ∧ xg.callers = [cl] ∧ cl.frm.code = mainB0.blk_code.drop 3 ∧
    InDef gDf xg.top ∧ xg.top.code = [] ∧
    Reach6 g8retP F x ∧ x.callers = [] ∧ InDef mainDf x.top ∧ x.top.code = cl.frm.code := by
  obtain ⟨F, xg, x, -, -, hRg, hlen, hgc, -, hR, hcs, hxc, -⟩ := g8_resume_reached
  obtain ⟨cl, hcl⟩ : ∃ cl, xg.callers = [cl] := List.length_eq_one_iff.mp hlen
  have hpc := g8ret_resume_pc hRg hcl
  have hG : InDef gDf xg.top := by
    rcases g8ret_twoFrame hRg with ⟨hcs', -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
    · rw [hcs'] at hcl; cases hcl
    · exact hG
  have hM : InDef mainDf x.top := by
    rcases g8ret_twoFrame hR with ⟨-, hM⟩ | h2
    · exact hM
    · obtain ⟨_, _, _, _, _, _, _, _, _, h3, _⟩ := h2
      rw [hcs] at h3; cases h3
  exact ⟨F, xg, x, cl, hRg, hcl, hpc, hG, hgc, hR, hcs, hM, by rw [hxc, hpc]⟩

end run

end corpus

end Equiv.Whole.ReachTwoFrameF6
