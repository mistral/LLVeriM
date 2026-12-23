import Equiv.Whole.RunHypG8cgF6
import Equiv.Whole.RunHypG8csF6State

/-!
# `RunHypF6` for g8_callee_global along the run (`G8cgState`, discharged)

`RunHypG8cgF6.runHypF6_g8cg_of_state`
reduces `RunHypF6 cgP` to `G8cgState` at every `Reach6 cgP` position. This file proves
`G8cgState` at every reached position, which gives the premise-free `runHypF6_g8cg : RunHypF6 cgP`
(std-3 axioms). The pattern is `RunHypG8retF6State`: `G8cgInvM` is closed under one
`VStep6` from a reached position (`g8cgInvM_step`), because only an instruction step lands on
`@main`'s first three code suffixes (`step_into`):
- a call enters `@put`, whose code has length 2;
- a jump goes from `@main`'s entry to `%yes`/`%no` (empty code), and the other blocks end in `ret`;
- a return resumes the caller at `drop 3` (`cg_resume_pc`);
- g8_callee_global has no declaration and no intrinsic head, so there is no library step.

Conjuncts:
- (i), keys below `lowBound + 13` at the `alloca`, and (ii), `%x` an `i64` at the call:
  `reach_g8cgInvM`;
- (iii), `%p` in `[0, 2^64)` at `@put`'s `store` (`G8cgInvP`): the call binds `@put`'s `%x` to the
  caller's `i64` through `CallPin`, `callSt` and `argFrame`, and `inttoptr` of it is in range
  (`inttoptr_range`);
- (iv) and (v), `G8cgPutSlot`: `SlotG` at `@put`'s `store` (`slotG_put_store`) and at `@main`'s
  `load` (`slotG_main_load`), and `@gp`'s 8 bytes one pointer's at the `load`
  (`gpBytes_main_load`). They come from `GpAt` (section `gp`), proved at every reached position
  with a caller or a code of length at least 3 (`reach_gpAt`):
  - `@gp`'s global binding `(ag, some [aid])` is the entry's table entry (`AInv` from
    `interpreter_main_entry_runs6`, tied to `PinF4`'s state by `vpre_det`), and `VStep6` keeps
    the globals;
  - `x.log aid = none` (`aid` is at most the provenance and the `alloca` logs the next one,
    `gpCore_alloc`),
    so `logG`'s entry of `aid` is `@gp`'s global entry (`slotG_of_core`);
  - `@gp`'s 8 bytes stay owned by `aid` through the varargs block (`ownPres_va`), the `alloca`,
    the call (`callSt`), `@put`'s `store` and the `ret void` (`retv_term_st`, frame `[]`); after
    the `store` they are `%p`'s bytes (`store_gp`, `gp_ptrBytes_store`), and the `void`
    `callPost` carries them back to the `load`.
-/

namespace Equiv.Whole.RunHypG8cgF6State
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypG8cgF6
open Equiv.Whole.RunHypG8csF6 (putName putName_ne_main hint_put)
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Code facts -/

set_option maxRecDepth 10000 in
theorem main_len : cgMainB0.blk_code.length = 6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  rw [hm]; rfl

set_option maxRecDepth 10000 in
theorem put_len : cgPutB0.blk_code.length = 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, -⟩ := cg_facts
  rw [hg]; rfl

theorem len_drop (j : Nat) : (cgMainB0.blk_code.drop j).length = 6 - j := by
  rw [List.length_drop, main_len]

theorem shape_len_le {x : VPos} (h : G8cgShape x) : x.top.code.length ≤ 6 := by
  rcases h with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
  · simp
  · rw [List.length_drop, main_len]; omega
  · rw [List.length_drop, put_len]; omega

/-- A `G8cgShape` code of length at least 3 is `@main`'s `drop (6 - length)`. -/
theorem shape_len {x : VPos} (h : G8cgShape x) (n : Nat) (hn : 3 ≤ n) (hl : x.top.code.length = n) :
    x.top.code = cgMainB0.blk_code.drop (6 - n) := by
  rcases h with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h] at hl ⊢
  · simp at hl; omega
  · rw [List.length_drop, main_len] at hl
    obtain rfl : k = 6 - n := by omega
    rfl
  · rw [List.length_drop, put_len] at hl; omega

set_option maxRecDepth 10000 in
theorem main_term : ∃ iid dt e l1 l2 md, cgMainB0.blk_term = ((iid, TERM_Br (dt, e) l1 l2), md) ∧
    RM.find l1 (ocfg_map (blks (df_instrs cgMainDf))) = some cgYesB ∧
    RM.find l2 (ocfg_map (blks (df_instrs cgMainDf))) = some cgNoB := by
  refine ⟨_, _, _, _, _, _, by unfold cgMainB0 cgMainDf cgV; rfl, ?_, ?_⟩
  · unfold cgYesB cgMainDf cgV; rfl
  · unfold cgNoB cgMainDf cgV; rfl

set_option maxRecDepth 10000 in
theorem yes_term : ∃ iid dt e md, cgYesB.blk_term = ((iid, TERM_Ret (dt, e)), md) :=
  ⟨_, _, _, _, by unfold cgYesB cgMainDf cgV; rfl⟩

set_option maxRecDepth 10000 in
theorem no_term : ∃ iid dt e md, cgNoB.blk_term = ((iid, TERM_Ret (dt, e)), md) :=
  ⟨_, _, _, _, by unfold cgNoB cgMainDf cgV; rfl⟩

set_option maxRecDepth 10000 in
theorem put_term : ∃ iid md, cgPutB0.blk_term = ((iid, TERM_Ret_void), md) :=
  ⟨_, _, by unfold cgPutB0 cgPutDf cgV; rfl⟩

set_option maxRecDepth 10000 in
theorem main_termOk : Equiv.Corr.termOkD5 [] cgMainB0.blk_term.1.2 = true := by
  unfold cgMainB0 cgMainDf cgV; decide +kernel

/-- **The resume pc**: whenever g8_callee_global has a caller, the caller resumes right after
`@main`'s call of `@put`, at `%q = load ptr, ptr @gp`. -/
theorem cg_resume_pc {F : FTab} {x : VPos} {cl : VCaller} (h : Reach6 cgP F x)
    (hcl : x.callers = [cl]) : cl.frm.code = cgMainB0.blk_code.drop 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, hy, hn, -, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  rcases cg_twoFrame h with ⟨hcs, -⟩ | ⟨cl', fr0, id, dt, f, args, anns, obs, md, hcs, hM, h2, -, -, -⟩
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
      rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [callPut1] at hk ⊢
      · exact hk.2
    · rw [hy, List.drop_nil] at hk; cases hk
    · rw [hn, List.drop_nil] at hk; cases hk

set_option maxRecDepth 10000 in
/-- No head of g8_callee_global is one of Vellvm's intrinsics. -/
theorem libIntr_none {x : VPos} (h : G8cgShape x) {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) : GlueF4.libIntr? i = none := by
  rcases cg_heads h with h | ⟨m, c', h, -⟩ | ⟨m, c', h⟩ | ⟨m, c', h, -⟩ | ⟨m, c', h, -⟩ | ⟨m, c', h⟩ |
      ⟨m, c', h⟩ | ⟨m, c', h⟩ | ⟨m, c', h, -⟩ <;>
    rw [h] at hc <;> simp only [List.cons.injEq, reduceCtorEq] at hc
  all_goals obtain ⟨rfl, -⟩ := hc
  all_goals first | rfl | simp [GlueF4.libIntr?, hni_put]

set_option maxRecDepth 10000 in
/-- **Only an instruction step reaches a code of length at least 4** (`@main`'s first three code
suffixes): a call enters `@put` (code of length 2), a jump goes to `%yes` or `%no` (empty code),
a return resumes at `drop 3` (length 3), and g8_callee_global makes no library call. -/
theorem step_into {F : FTab} {x y : VPos} (hx : Reach6 cgP F x)
    (h : VStep6 (lower cgP) F x y) (hy : 4 ≤ y.top.code.length) :
    ∃ i c, x.top.code = i :: c ∧ y.top.code = c ∧
      RunsTo F (denote_instr i x.top.va) x.st () y.st := by
  have hRy : Reach6 cgP F y := Equiv.Whole.F6Mutations.Reach6.steps hx (.step h (.refl _))
  have hdecl : (lower cgP).m_declarations = [] := by rw [lower_cg]; decide +kernel
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hyc, hnc, -⟩ := cg_facts
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, -⟩ | ⟨hl, hok⟩
  · cases hv with
    | instr fr i c cs s s' log log' hc _ hr _ => exact ⟨i, c, hc, rfl, hr⟩
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi =>
      exfalso
      rcases cg_twoFrame hRy with ⟨hcs, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · cases hcs
      · obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
        rw [hgb] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        rw [hk, List.length_drop, put_len] at hy; omega
    | jump fr cs s s' s'' log tgt b hc ht hb _ =>
      exfalso
      have hcode : b.blk_code.length ≥ 4 := hy
      rcases cg_twoFrame hx with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · obtain ⟨hmap, b', hb', -, hterm⟩ := hM
        rw [hbl] at hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl | rfl
        · obtain ⟨iid, dt, e, l1, l2, md, hT, h1, h2⟩ := main_term
          have hsucc := F6Typing.jump_succ (gl := [])
            (by have e : fr.term = cgMainB0.blk_term := hterm; rw [e]; exact main_termOk) ht
          change RM.find tgt fr.bmap = some b at hb
          rw [hmap] at hb
          rw [hterm, hT] at hsucc
          simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at hsucc
          rcases hsucc with rfl | rfl
          · rw [h1] at hb; cases hb; rw [hyc] at hcode; simp at hcode
          · rw [h2] at hb; cases hb; rw [hnc] at hcode; simp at hcode
        · obtain ⟨iid, dt, e, md, hT⟩ := yes_term
          rw [hterm, hT] at ht; exact RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
        · obtain ⟨iid, dt, e, md, hT⟩ := no_term
          rw [hterm, hT] at ht; exact RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
      · obtain ⟨-, b', hb', -, hterm⟩ := hG
        rw [hgb] at hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        subst hb'
        obtain ⟨iid, md, hT⟩ := put_term
        rw [hterm, hT] at ht
        have h' : RunsTo F (denote_terminator ((iid, TERM_Ret_void), md)) s
            (.inr Vellvm.Semantics.Denotation.NONE) s := by
          intro T O r _ k
          exact .of_eq (VRun_term_ret_void r iid md k s)
        have e := (RunHypF3Reach.RunsTo.det ht h').1
        cases e
    | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
      exfalso
      rcases cg_twoFrame hx with ⟨hcs, -⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs, -⟩
      · cases hcs
      · simp only [List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        have h3 := cg_resume_pc hx rfl
        have : c.frm.code.length ≥ 4 := hy
        rw [h3, len_drop] at this; omega
  · exfalso
    cases hl with
    | intr fr i c cs s s' log log' n hc hn _ _ =>
      rw [libIntr_none (cg_shape hx) hc] at hn; cases hn
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hni _ _ =>
      have := hok i c hc hni
      rw [GlueF4.libIO?_nil hdecl] at this; cases this

/-! ## The `@main`-frame invariant -/

/-- **The `@main`-frame state invariant of g8_callee_global**: keys below a bound at the `alloca`,
`%a` a pointer at `%x = ptrtoint`, and `%x` an `i64` at the call of `@put`. -/
def G8cgInvM (x : VPos) : Prop :=
  (x.top.code = cgMainB0.blk_code →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (x.top.code = cgMainB0.blk_code.drop 1 →
    ∃ a, Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a))) ∧
  (x.top.code = cgMainB0.blk_code.drop 2 →
    ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)))

set_option maxRecDepth 10000 in
/-- **One F6 step keeps `G8cgInvM`**: `%a`'s `alloca` binds a pointer, and `%x = ptrtoint` of it
binds an `i64`; no step re-enters `@main`'s entry block. -/
theorem g8cgInvM_step {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hI : G8cgInvM x)
    (h : VStep6 (lower cgP) F x y) : G8cgInvM y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  have hS := cg_shape hx
  refine ⟨fun hy => ?_, fun hy => ?_, fun hy => ?_⟩
  · exfalso
    obtain ⟨i, c, hc, hyc, -⟩ := step_into hx h (by rw [hy, main_len]; omega)
    have := shape_len_le hS
    rw [hc, List.length_cons, ← hyc, hy, main_len] at this; omega
  · obtain ⟨i, c, hc, hyc, hr⟩ := step_into hx h (by rw [hy, len_drop]; omega)
    have h6 : x.top.code = cgMainB0.blk_code.drop 0 :=
      shape_len hS 6 (by omega) (by rw [hc, List.length_cons, ← hyc, hy, len_drop])
    rw [h6, hm] at hc
    simp only [List.drop, List.cons.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have he : Vellvm.Semantics.Attributes.explicit_alignment [al4] = some 4 := rfl
    have hAl := Equiv.Whole.RunHypF3Reach.alloca_al i32 4 x.st.1 rfl
    rw [← he] at hAl
    have hr' : RunsTo F _ x.st () _ :=
      Equiv.Whole.RunHypF3Reach.alloca_step F aId i32 [al4] m1 x.top.va rfl x.st _ _ hAl
    rw [(RunHypF3Reach.RunsTo.det hr hr').2]
    exact ⟨_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩
  · obtain ⟨i, c, hc, hyc, hr⟩ := step_into hx h (by rw [hy, len_drop]; omega)
    have h5 : x.top.code = cgMainB0.blk_code.drop 1 :=
      shape_len hS 5 (by omega) (by rw [hc, List.length_cons, ← hyc, hy, len_drop])
    obtain ⟨a, ha⟩ := hI.2.1 h5
    rw [h5, hm] at hc
    simp only [List.drop, List.cons.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    obtain ⟨n, hr'⟩ := Equiv.Whole.F6Mutations.ptrtoint_local_step F xId aId m2 x.top.va x.st a ha
    rw [(RunHypF3Reach.RunsTo.det hr hr').2]
    exact ⟨_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩

theorem g8cgInvM_steps {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hI : G8cgInvM x)
    (h : VSteps6 (lower cgP) F x y) : G8cgInvM y := by
  induction h with
  | refl => exact hI
  | step h1 _ ih =>
    exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _))) (g8cgInvM_step hx hI h1)

set_option maxRecDepth 100000 in
/-- **Every reached position of g8_callee_global satisfies `G8cgInvM`.** At `@main`'s entry,
Vellvm's keys are below `lowBound + 13 < 2^20` (`entryPin4_F6`'s keys, then the varargs block,
`keysBelow_va`). -/
theorem reach_g8cgInvM {F : FTab} {x : VPos} (h : Reach6 cgP F x) : G8cgInvM x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 cgP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine g8cgInvM_steps hR0 ?_ hs
  obtain ⟨hdf, hgl, -, -, hfM, hargs, hnP, -⟩ := cg_facts
  have hglob : (lower cgP).m_globals = [cgGp] := by rw [lower_cg, hgl]
  have hba : mcfg_block_addresses (lower cgP) = [] := by rw [lower_cg]; decide +kernel
  have hnd : (((lower cgP).m_declarations ++ (lower cgP).m_definitions.map df_prototype).map dc_name ++
      (lower cgP).m_globals.map (·.g_ident)).Nodup := by rw [lower_cg]; decide +kernel
  have hal : ∀ g ∈ (lower cgP).m_globals, g.g_alias = false := by rw [hglob]; decide +kernel
  have hv : ∀ g ∈ (lower cgP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
    rw [hglob]; decide +kernel
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_cg corrP_cg
  obtain ⟨hV, -, -, ha⟩ := h4
  have hK := (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hV).1.choose_spec.keys
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_cg, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl
  · exact absurd (hnP ▸ hn) putName_ne_main
  rw [hfM] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args cgMainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hlb := lowBound_cg
  have hK' := Equiv.Whole.F6Mutations.keysBelow_va
    (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS
  refine ⟨fun _ => ⟨_, by omega, by omega, hK'⟩, fun h => ?_, fun h => ?_⟩
  · have := congrArg List.length h
    simp only [entryFrm, len_drop, main_len] at this
    omega
  · have := congrArg List.length h
    simp only [entryFrm, len_drop, main_len] at this
    omega

/-! ## `@put`'s `%x` and `%p` (conjunct (iii)) -/

theorem vstep_of6 {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (h : VStep6 (lower cgP) F x y) :
    VStep (lower cgP) F x y ∧ CallPin (lower cgP) F x y := by
  have hdecl : (lower cgP).m_declarations = [] := by rw [lower_cg]; decide +kernel
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, hp⟩ | ⟨hl, hok⟩
  · exact ⟨hv, hp⟩
  · exfalso
    cases hl with
    | intr fr i c cs s s' log log' n hc hn _ _ =>
      rw [libIntr_none (cg_shape hx) hc] at hn; cases hn
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hni _ _ =>
      have := hok i c hc hni
      rw [GlueF4.libIO?_nil hdecl] at this; cases this

set_option maxRecDepth 10000 in
theorem put_args : df_args cgPutDf = [xId] := by unfold cgPutDf cgV; rfl

theorem lookup_callSt_put (s : FusedS) (t : dtyp) (v : dvalue) :
    Maps.lookup xId (locals (callSt s cgPutDf [(t, v)])) = some v := by
  show Maps.lookup xId (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) (List.zip (df_args cgPutDf) _))) = _
  rw [put_args]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 10000 in
theorem main4_ne_put : cgMainB0.blk_code.drop 4 ≠ cgPutB0.blk_code := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  rw [hm, hg]; simp

set_option maxRecDepth 10000 in
theorem main5_ne_put1 : cgMainB0.blk_code.drop 5 ≠ cgPutB0.blk_code.drop 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  rw [hm, hg]; simp

/-- **`@put`'s part of the invariant**: `%x` an `i64` at `@put`'s entry, `%p` in range at its
`store`. -/
def G8cgInvP (x : VPos) : Prop :=
  (x.top.code = cgPutB0.blk_code →
    ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i))) ∧
  (x.top.code = cgPutB0.blk_code.drop 1 →
    ∃ A pr, Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, pr))) ∧
      0 ≤ A.toInt ∧ A.toInt < 2 ^ 64)

/-- A step from a reached position to a code of length 1 or 2 is an instruction step or a call. -/
theorem step_short {F : FTab} {x y : VPos} (hx : Reach6 cgP F x)
    (h : VStep6 (lower cgP) F x y) (hy1 : 1 ≤ y.top.code.length) (hy2 : y.top.code.length ≤ 2) :
    (∃ i c, x.top.code = i :: c ∧ y.top.code = c ∧ isCall i = false ∧
      RunsTo F (denote_instr i x.top.va) x.st () y.st) ∨
    (∃ i c, x.top.code = i :: c ∧ isCall i = true) := by
  obtain ⟨hv, -⟩ := vstep_of6 hx h
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hyc, hnc, -⟩ := cg_facts
  cases hv with
  | instr fr i c cs s s' log log' hc hi hr _ => exact .inl ⟨i, c, hc, rfl, hi, hr⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi => exact .inr ⟨i, c, hc, hi⟩
  | jump fr cs s s' s'' log tgt b hc ht hb _ =>
    exfalso
    have hcode : b.blk_code.length ≥ 1 := hy1
    rcases cg_twoFrame hx with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
    · obtain ⟨hmap, b', hb', -, hterm⟩ := hM
      rw [hbl] at hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl | rfl
      · obtain ⟨iid, dt, e, l1, l2, md, hT, h1, h2⟩ := main_term
        have hsucc := F6Typing.jump_succ (gl := [])
          (by have e : fr.term = cgMainB0.blk_term := hterm; rw [e]; exact main_termOk) ht
        change RM.find tgt fr.bmap = some b at hb
        rw [hmap] at hb
        rw [hterm, hT] at hsucc
        simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at hsucc
        rcases hsucc with rfl | rfl
        · rw [h1] at hb; cases hb; rw [hyc] at hcode; simp at hcode
        · rw [h2] at hb; cases hb; rw [hnc] at hcode; simp at hcode
      · obtain ⟨iid, dt, e, md, hT⟩ := yes_term
        rw [hterm, hT] at ht; exact RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
      · obtain ⟨iid, dt, e, md, hT⟩ := no_term
        rw [hterm, hT] at ht; exact RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
    · obtain ⟨-, b', hb', -, hterm⟩ := hG
      rw [hgb] at hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      subst hb'
      obtain ⟨iid, md, hT⟩ := put_term
      rw [hterm, hT] at ht
      have h' : RunsTo F (denote_terminator ((iid, TERM_Ret_void), md)) s
          (.inr Vellvm.Semantics.Denotation.NONE) s := by
        intro T O r _ k
        exact .of_eq (VRun_term_ret_void r iid md k s)
      have e := (RunHypF3Reach.RunsTo.det ht h').1
      cases e
  | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
    exfalso
    rcases cg_twoFrame hx with ⟨hcs, -⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs, -⟩
    · cases hcs
    · simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      have h3 := cg_resume_pc hx rfl
      have : c.frm.code.length ≤ 2 := hy2
      rw [h3, len_drop] at this; omega

set_option maxRecDepth 10000 in
/-- **One F6 step keeps `G8cgInvM ∧ G8cgInvP`.** -/
theorem g8cgInvP_step {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hM : G8cgInvM x) (hI : G8cgInvP x)
    (h : VStep6 (lower cgP) F x y) : G8cgInvP y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  have hS := cg_shape hx
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases step_short hx h (by rw [hy, put_len]; omega) (by rw [hy, put_len]; omega) with
      ⟨i, c, hc, hyc, -, -⟩ | ⟨i, c, hc, hi⟩
    · exfalso
      have h3 : x.top.code = cgMainB0.blk_code.drop 3 :=
        shape_len hS 3 (by omega) (by rw [hc, List.length_cons, ← hyc, hy, put_len])
      rw [h3] at hc
      have : cgMainB0.blk_code.drop 4 = c := by rw [← List.tail_drop, hc]; rfl
      exact main4_ne_put (this.trans (hyc.symm.trans hy))
    · -- the call of `@put`
      have h2 : x.top.code = cgMainB0.blk_code.drop 2 := by
        rcases cg_heads hS with h0 | ⟨m, c', h', -⟩ | ⟨m, c', h'⟩ | ⟨md, c', h', h2⟩ | ⟨m, c', h', -⟩ |
            ⟨m, c', h'⟩ | ⟨m, c', h'⟩ | ⟨m, c', h'⟩ | ⟨m, c', h', -⟩
        · rw [h0] at hc; cases hc
        all_goals first
          | exact h2
          | (rw [h'] at hc; obtain ⟨rfl, -⟩ := List.cons.inj hc; cases hi)
      have h' := h2.symm.trans hc
      obtain ⟨-, hp⟩ := vstep_of6 hx h
      obtain ⟨ix, hix⟩ := hM.2.2 h2
      obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hieq, hdm, hb0, hF, rfl⟩ := hp _ _ hc hi
      rw [h2, hm] at hc
      simp only [List.drop, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      simp only [callPut1, Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq,
        ident.ID_Global.injEq] at hieq
      obtain ⟨⟨rfl, ⟨rfl, hname⟩, rfl, rfl, rfl⟩, rfl⟩ := hieq
      obtain ⟨hdefs, -, -, -, -, -, -, hmain, -⟩ := cg_facts
      rw [lower_cg, hdefs] at hdm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl
      rotate_left
      · exact absurd (hname.trans hmain) putName_ne_main
      cases hF with
      | cons h1 hF =>
        cases hF
        have e1 := RunHypF3Reach.EvalTo.det h1 (Equiv.Whole.RunHypG8csF6.evalTo_local (x := x) hix)
        subst e1
        exact ⟨ix, lookup_callSt_put x.st i64 _⟩
  · rcases step_short hx h (by rw [hy, List.length_drop, put_len]; omega) (by rw [hy, List.length_drop, put_len]; omega) with
      ⟨i, c, hc, hyc, -, hr⟩ | ⟨i, c, hc, hi⟩
    · have hl2 : x.top.code.length = 2 := by rw [hc, List.length_cons, ← hyc, hy, List.length_drop, put_len]
      rcases hS with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [h0] at hl2; simp at hl2
      · exfalso
        rw [hk, len_drop] at hl2
        obtain rfl : k = 4 := by omega
        rw [hk] at hc
        have : cgMainB0.blk_code.drop 5 = c := by rw [← List.tail_drop, hc]; rfl
        exact main5_ne_put1 (this.trans (hyc.symm.trans hy))
      · rw [hk, List.length_drop, put_len] at hl2
        obtain rfl : k = 0 := by omega
        obtain ⟨ix, hix⟩ := hI.1 (by rw [hk]; rfl)
        rw [hk, hg] at hc
        simp only [List.drop, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        have hr' : RunsTo F _ x.st () _ := Equiv.Whole.F6Mutations.inttoptr_step F pId (locE xId) mdI x.top.va x.st ix hix
        rw [(RunHypF3Reach.RunsTo.det hr hr').2]
        exact ⟨_, none, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, Equiv.Whole.RunHypG8csF6State.inttoptr_range ix⟩
    · exfalso
      obtain ⟨-, hp⟩ := vstep_of6 hx h
      obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hieq, hdm, hb0, hF, rfl⟩ := hp _ _ hc hi
      obtain ⟨hdefs, -, -, hput, hmainB, -, -, -⟩ := cg_facts
      rw [lower_cg, hdefs] at hdm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
      have hl := congrArg List.length hy
      rw [List.length_drop, put_len] at hl
      rcases hdm with rfl | rfl
      · rw [hput] at hb0; cases hb0
        simp only [entryFrm, put_len] at hl; omega
      · rw [hmainB] at hb0; cases hb0
        simp only [entryFrm, main_len] at hl; omega

theorem g8cgInv_steps {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hM : G8cgInvM x) (hI : G8cgInvP x)
    (h : VSteps6 (lower cgP) F x y) : G8cgInvM y ∧ G8cgInvP y := by
  induction h with
  | refl => exact ⟨hM, hI⟩
  | step h1 _ ih =>
    exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _))) (g8cgInvM_step hx hM h1)
      (g8cgInvP_step hx hM hI h1)

set_option maxRecDepth 100000 in
/-- **Every reached position of g8_callee_global satisfies `G8cgInvP`**: at `@main`'s entry both
clauses are vacuous (code of length 6). -/
theorem reach_g8cgInvP {F : FTab} {x : VPos} (h : Reach6 cgP F x) : G8cgInvP x := by
  have hM := reach_g8cgInvM h
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 cgP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine (g8cgInv_steps hR0 (reach_g8cgInvM hR0) ?_ hs).2
  obtain ⟨hdf, -, -, -, hfM, -, hnP, -⟩ := cg_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, -, -, -, rfl⟩ := he
  rw [lower_cg, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl
  · exact absurd (hnP ▸ hn) putName_ne_main
  rw [hfM] at hb; cases hb
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg List.length h
    simp only [entryFrm, main_len, put_len] at this
    omega
  · have := congrArg List.length h
    simp only [entryFrm, main_len, List.length_drop, put_len] at this
    omega

/-! ## `G8cgState` from the `@main`-frame invariant and `G8cgPutSlot`

`G8cgPutSlot` is discharged below (section `gp`, `g8cgPutSlot_of_reach`); nothing is left open. -/

/-- `G8cgState`'s conjuncts (iv) and (v), about `@gp`'s slot (`SlotG`) and `@gp`'s bytes after the
call. Proved at every reached position by `g8cgPutSlot_of_reach` (section `gp`). -/
def G8cgPutSlot (x : VPos) : Prop :=
  (x.top.code = cgPutB0.blk_code.drop 1 ∨ x.top.code = cgMainB0.blk_code.drop 3 → SlotG x) ∧
  (x.top.code = cgMainB0.blk_code.drop 3 →
    ∃ ag aid pp ow, Maps.lookup gpId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ag.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

/-- **`G8cgState` at a reached position**, given `G8cgPutSlot`; conjuncts (i)
and (ii) come from `reach_g8cgInvM`, (iii) from `reach_g8cgInvP`. -/
theorem g8cgState_of_reach (hP : ∀ F x, Reach6 cgP F x → G8cgPutSlot x) {F : FTab} {x : VPos}
    (h : Reach6 cgP F x) : G8cgState x :=
  let hI := reach_g8cgInvM h
  let hQ := hP F x h
  ⟨hI.1, hI.2.2, (reach_g8cgInvP h).2, hQ.1, hQ.2⟩

/-- **`RunHypF6` for g8_callee_global** from `G8cgPutSlot`; `runHypF6_g8cg` discharges it. -/
theorem runHypF6_g8cg_of_putSlot (hP : ∀ F x, Reach6 cgP F x → G8cgPutSlot x) : RunHypF6 cgP :=
  runHypF6_g8cg_of_state fun _ _ h => g8cgState_of_reach hP h


/-! ## `@gp`'s slot along the run (`G8cgPutSlot`'s conjuncts iv and v)

`GpAt` holds at every reached position that has a caller or a code of length at least 3 (`Guard`:
`@put`'s frame, and `@main` up to its `load` from `@gp`). The `alloca` logs a fresh provenance,
above `@gp`'s; the call, `inttoptr` and the return keep the memory; `@put`'s `store` writes one
pointer's 8 bytes into `@gp`'s slot, and the return carries them back to the `load`. -/

section gp
open Equiv.Whole.F6PtrMixRun (allocSt nkS npS read_allocSt_out read_setRange_in baseBytes_ptr_get
  baseBytes_ptr_len)
open Equiv.Whole.F6RunHypInst (alloca_res lt_nk)

/-- `@gp`'s slot in a state and a log: `@gp` is bound to `(ag, some [aid])`, in range and
8-aligned; `aid` is issued, not logged by an `alloca`, and owns the 8 bytes from `ag`. -/
def GpCore (st : FusedS) (log : N → Option LogE) (ag : Z) (aid : N) : Prop :=
  Maps.lookup gpId (globals st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))) ∧
  0 ≤ ag.toInt ∧ ag.toInt + 8 ≤ 2 ^ 64 ∧ (8 : Int) ∣ ag.toInt ∧
  log aid = none ∧ aid.toNat ≤ st.1.state_provenance.toNat ∧
  ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (ag.toInt + i)) = some (mb, some aid)

/-- The 8 bytes from `ag` are one pointer's. -/
def PtrBytes (st : FusedS) (ag : Z) : Prop :=
  ∃ pp ow, ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (ag.toInt + j)) =
    some (BYTE_Pointer pp (N.ofNat j), ow)

/-- **`@gp`'s invariant**: its slot; one pointer's bytes at `@main`'s `load`; with a caller, the
callee's memory frame is the empty frame over the caller's, the caller resumes by a `void`
`callPost`, and at `@put`'s `ret` the slot holds one pointer's bytes. -/
def GpAt (x : VPos) : Prop :=
  ∃ ag aid, GpCore x.st x.log ag aid ∧
    (x.top.code = cgMainB0.blk_code.drop 3 → PtrBytes x.st ag) ∧
    (∀ cl, x.callers = [cl] →
      x.st.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cl.st.1.state_memory_stack.Memory_stack_frame_stack [] ∧
      (∃ md, metadata_range md = none ∧
        cl.kV = Equiv.Sim.Call.callPost (IVoid 0) (DTYPE_Base DTYPE_Void) [] md) ∧
      (x.top.code = [] → PtrBytes x.st ag))

/-- Where `GpAt` is claimed: with a caller, or at a code of length at least 3. -/
def Guard (x : VPos) : Prop := x.callers ≠ [] ∨ 3 ≤ x.top.code.length

theorem not_guard_main {x : VPos} (hcs : x.callers = []) {k : Nat} (hk : 4 ≤ k)
    (hc : x.top.code = cgMainB0.blk_code.drop k) : ¬ Guard x := by
  rintro (h | h)
  · exact h hcs
  · rw [hc, len_drop] at h; omega

theorem not_guard_nil {x : VPos} (hcs : x.callers = []) (hc : x.top.code = []) : ¬ Guard x := by
  rintro (h | h)
  · exact h hcs
  · rw [hc] at h; simp at h

set_option maxRecDepth 10000 in
/-- `%a = alloca i32` logs `npS s`, a provenance above `@gp`'s, and allocates past `@gp`'s bytes. -/
theorem gpCore_alloc {F : FTab} {m : List (metadata dtyp)} {s : FusedS} {log log' : N → Option LogE}
    {ag : Z} {aid : N} (h : GpCore s log ag aid)
    (hl : logAfter F ((IId aId, INSTR_Alloca i32 [al4]), m) s (allocSt s aId i32 4) log log') :
    GpCore (allocSt s aId i32 4) log' ag aid := by
  obtain ⟨hg, h0, h8, hd, hn, hp, ho⟩ := h
  obtain ⟨n, v, base, aid', -, hlv, hpo, hlog⟩ := hl
  have e : Maps.lookup aId (locals (allocSt s aId i32 4)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [e] at hlv
  cases hlv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hgt : s.1.state_provenance.toNat < (npS s).toNat :=
    Equiv.Ops.next_provenance_toNat_gt s.1.state_provenance
  have hpv : (allocSt s aId i32 4).1.state_provenance = npS s := rfl
  have hne : aid ≠ npS s := fun e => by subst e; omega
  refine ⟨hg, h0, h8, hd, by rw [hlog]; simp only [hne]; exact hn, by rw [hpv]; omega,
    fun i hi => ?_⟩
  obtain ⟨mb, hmb⟩ := ho i hi
  exact ⟨mb, by rw [read_allocSt_out s aId i32 4 _ (lt_nk hmb 4)]; exact hmb⟩

/-- The call state keeps `@gp`'s slot (`callSt_mem`), with a larger provenance. -/
theorem gpCore_callSt {s : FusedS} {log : N → Option LogE} {ag : Z} {aid : N} (h : GpCore s log ag aid)
    (df : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) : GpCore (callSt s df args) log ag aid := by
  obtain ⟨hg, h0, h8, hd, hn, hp, ho⟩ := h
  have hgt := Equiv.Ops.next_provenance_toNat_gt s.1.state_provenance
  have hpv : (callSt s df args).1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance := rfl
  exact ⟨hg, h0, h8, hd, hn, by rw [hpv]; omega, ho⟩

set_option maxRecDepth 10000 in
/-- **`@put`'s `store ptr %p, ptr @gp`** writes `%p`'s 8 bytes into `@gp`'s slot. -/
theorem store_gp {F : FTab} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {s s' : FusedS} {ag : Z} {aid : N} {pp : Vellvm.Semantics.Interfaces.Pointer.ptr}
    (hg : Maps.lookup gpId (globals s) = some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))))
    (ho : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (ag.toInt + i)) = some (mb, some aid))
    (hp : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer pp)))
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, gpE) [al8]), md) va) s () s') :
    s' = (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid ag.toInt
      (Equiv.Whole.F6Mutations.baseBytes DTYPE_Pointer (DVALUE_Pointer pp))), s.2) := by
  obtain ⟨σ', hR, rfl⟩ := Equiv.Whole.RelF4.store_run_inv F 0 ptrT ptrT (locE pId) gpE [al8] md va s s'
    _ _ rfl hp hg hr
  have h2 := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp
    (Equiv.Whole.F6Mutations.store_base_eq DTYPE_Pointer (DVALUE_Pointer pp) s.1 ag aid
      (fun i hi => ho i (by rw [Equiv.Whole.F6Mutations.ss_ptr] at hi; exact hi)))
  have h3 := hR.symm.trans h2
  cases h3
  rfl

set_option maxRecDepth 10000 in
theorem gp_ptrBytes_store (s : FusedS) (ag : Z) (aid : N) (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem s.1
      (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid ag.toInt
        (Equiv.Whole.F6Mutations.baseBytes DTYPE_Pointer (DVALUE_Pointer pp))))) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer pp (N.ofNat j), some aid) := by
  intro j hj
  have hlen := baseBytes_ptr_len pp
  rw [read_setRange_in s.1 aid ag _ j (by omega), baseBytes_ptr_get]

/-! ### Code facts for the step -/

/-- **The frame cases of g8_callee_global**: `@main` with no caller, or `@put` with one. -/
theorem cg_frames {F : FTab} {x : VPos} (h : Reach6 cgP F x) :
    (x.callers = [] ∧ (x.top.code = [] ∨ ∃ k, x.top.code = cgMainB0.blk_code.drop k)) ∨
      (∃ cl, x.callers = [cl] ∧ ∃ k, x.top.code = cgPutB0.blk_code.drop k) := by
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hy, hn, -⟩ := cg_facts
  rcases cg_twoFrame h with ⟨hcs, hM⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs, -, -, -, -, hG⟩
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
    rw [hbl] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact .inl ⟨hcs, .inr ⟨k, hk⟩⟩
    · exact .inl ⟨hcs, .inl (by rw [hk, hy, List.drop_nil])⟩
    · exact .inl ⟨hcs, .inl (by rw [hk, hn, List.drop_nil])⟩
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
    rw [hgb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact .inr ⟨cl, hcs, k, hk⟩

theorem main_step_code {x y : VPos} {k : Nat} {i : VInstrT} {c : code dtyp}
    (hk : x.top.code = cgMainB0.blk_code.drop k) (hc : x.top.code = i :: c) (hy : y.top.code = c) :
    y.top.code = cgMainB0.blk_code.drop (k + 1) := by
  rw [hy, ← List.tail_drop, ← hk, hc]; rfl

theorem main_drop_len {x : VPos} {j k : Nat} (hj : x.top.code = cgMainB0.blk_code.drop j)
    (hk : x.top.code = cgMainB0.blk_code.drop k) (hj6 : j ≤ 6) (hk6 : k ≤ 6) : j = k := by
  have := congrArg List.length (hj.symm.trans hk)
  rw [len_drop, len_drop] at this; omega

set_option maxRecDepth 10000 in
theorem callPut_md : ∃ md c, cgMainB0.blk_code.drop 2 = callPut1 md :: c ∧ metadata_range md = none := by
  refine ⟨_, _, by unfold cgMainB0 cgMainDf cgV; rfl, ?_⟩; with_unfolding_all rfl

set_option maxRecDepth 10000 in
/-- **A step from `@main`'s empty code** stays at an empty code with no caller: a jump lands on
`%yes` or `%no`, and `@main` has no caller to return to. -/
theorem main_nil_step {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (h : VStep6 (lower cgP) F x y)
    (hcs : x.callers = []) (hc : x.top.code = []) : y.callers = [] ∧ y.top.code = [] := by
  obtain ⟨hv, -⟩ := vstep_of6 hx h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, hyc, hnc, -⟩ := cg_facts
  rcases Equiv.Whole.RunHypG8csF6State.step_nil hv hc with ⟨hycl, tgt, b, s', ht, hb, hytop⟩ | ⟨cl, cs, hcl, -⟩
  · refine ⟨hycl.trans hcs, ?_⟩
    rw [hytop]
    show b.blk_code = []
    obtain ⟨hmap, b', hb', -, hterm⟩ : InDef cgMainDf x.top := by
      rcases cg_twoFrame hx with ⟨-, hM⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs', -⟩
      · exact hM
      · rw [hcs] at hcs'; cases hcs'
    rw [hbl] at hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl
    · obtain ⟨iid, dt, e, l1, l2, md, hT, h1, h2⟩ := main_term
      have hsucc := F6Typing.jump_succ (gl := []) (by rw [hterm]; exact main_termOk) ht
      rw [hmap] at hb
      rw [hterm, hT] at hsucc
      simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at hsucc
      rcases hsucc with rfl | rfl
      · rw [h1] at hb; cases hb; exact hyc
      · rw [h2] at hb; cases hb; exact hnc
    · obtain ⟨iid, dt, e, md, hT⟩ := yes_term
      rw [hterm, hT] at ht; exact (RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht).elim
    · obtain ⟨iid, dt, e, md, hT⟩ := no_term
      rw [hterm, hT] at ht; exact (RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht).elim
  · rw [hcs] at hcl; cases hcl

/-! ### One step keeps `Guard → GpAt` -/

set_option maxRecDepth 10000 in
/-- **A step of `@main`** keeps `Guard → GpAt`: the `alloca` and `ptrtoint` keep `@gp`'s slot,
the call enters `@put` over an empty frame with a `void` `callPost`, and from the `load` on (or at
an empty code) `Guard` fails. -/
theorem gpAt_main_step {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hI : Guard x → GpAt x)
    (h : VStep6 (lower cgP) F x y) (hcs : x.callers = []) {k : Nat}
    (hk : x.top.code = cgMainB0.blk_code.drop k) (hG : Guard y) : GpAt y := by
  obtain ⟨hv, hp⟩ := vstep_of6 hx h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
  have hnc : ∀ {y : VPos}, y.callers = x.callers → (∀ cl, y.callers = [cl] → False) := fun h cl h' => by
    rw [h, hcs] at h'; cases h'
  rcases k with _ | _ | _ | _ | _ | _ | k
  · -- `%a = alloca i32, align 4`
    have hk' := hk; rw [hm] at hk'; simp only [List.drop_zero] at hk'
    obtain ⟨htop, hcl, hr, hl⟩ := Equiv.Whole.RunHypG8csF6State.step_instr hv hk' rfl
    have hs := alloca_res (al := 4) rfl rfl rfl hr
    rw [hs] at hl
    have hyk := main_step_code hk hk' (by rw [htop])
    obtain ⟨ag, aid, hC, -, -⟩ := hI (.inr (by rw [hk, len_drop]; omega))
    refine ⟨ag, aid, by rw [hs]; exact gpCore_alloc hC hl, fun h => ?_, fun cl h => (hnc hcl cl h).elim⟩
    exact absurd (main_drop_len hyk h (by omega) (by omega)) (by omega)
  · -- `%x = ptrtoint ptr %a to i64`
    have hk' := hk; rw [hm] at hk'; simp only [List.drop] at hk'
    obtain ⟨htop, hcl, hr, hl⟩ := Equiv.Whole.RunHypG8csF6State.step_instr hv hk' rfl
    obtain ⟨a, ha⟩ := (reach_g8cgInvM hx).2.1 hk
    obtain ⟨n, hr'⟩ := Equiv.Whole.F6Mutations.ptrtoint_local_step F xId aId m2 x.top.va x.st a ha
    have hs := (RunHypF3Reach.RunsTo.det hr hr').2
    have hlog : y.log = x.log := hl
    have hyk := main_step_code hk hk' (by rw [htop])
    obtain ⟨ag, aid, hC, -, -⟩ := hI (.inr (by rw [hk, len_drop]; omega))
    refine ⟨ag, aid, by rw [hs, hlog]; exact hC, fun h => ?_, fun cl h => (hnc hcl cl h).elim⟩
    exact absurd (main_drop_len hyk h (by omega) (by omega)) (by omega)
  · -- the call of `@put`
    obtain ⟨md, c, hd, hmd⟩ := callPut_md
    obtain ⟨ag, aid, hC, -, -⟩ := hI (.inr (by rw [hk, len_drop]; omega))
    obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hieq, hdm, hb0, hF, rfl⟩ := hp _ _ (hk.trans hd) rfl
    simp only [callPut1, Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq,
      ident.ID_Global.injEq] at hieq
    obtain ⟨⟨rfl, ⟨rfl, hname⟩, rfl, rfl, rfl⟩, rfl⟩ := hieq
    obtain ⟨hdefs, -, -, hput, -, -, -, hmain, -⟩ := cg_facts
    rw [lower_cg, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl
    rotate_left
    · exact absurd (hname.trans hmain) putName_ne_main
    rw [hput] at hb0; cases hb0
    refine ⟨ag, aid, gpCore_callSt hC _ _, fun h => ?_, fun cl hcl => ?_⟩
    · have := congrArg List.length h
      simp only [entryFrm, put_len, len_drop] at this
      exact absurd this (by decide)
    · simp only [hcs, List.cons.injEq, and_true] at hcl
      subst hcl
      refine ⟨rfl, ⟨md, hmd, rfl⟩, fun h => ?_⟩
      have := congrArg List.length h
      simp [entryFrm, put_len] at this
  · -- `%q = load ptr, ptr @gp`: `Guard` fails after it
    have hk' := hk; rw [hm] at hk'; simp only [List.drop] at hk'
    obtain ⟨htop, hcl, -, -⟩ := Equiv.Whole.RunHypG8csF6State.step_instr hv hk' rfl
    exact (not_guard_main (hcl.trans hcs) (Nat.le_refl 4) (main_step_code hk hk' (by rw [htop])) hG).elim
  · have hk' := hk; rw [hm] at hk'; simp only [List.drop] at hk'
    obtain ⟨htop, hcl, -, -⟩ := Equiv.Whole.RunHypG8csF6State.step_instr hv hk' rfl
    exact (not_guard_main (hcl.trans hcs) (by omega) (main_step_code hk hk' (by rw [htop])) hG).elim
  · have hk' := hk; rw [hm] at hk'; simp only [List.drop] at hk'
    obtain ⟨htop, hcl, -, -⟩ := Equiv.Whole.RunHypG8csF6State.step_instr hv hk' rfl
    exact (not_guard_main (hcl.trans hcs) (by omega) (main_step_code hk hk' (by rw [htop])) hG).elim
  · have hnil : x.top.code = [] := by
      rw [hk]; exact List.drop_eq_nil_of_le (by rw [main_len]; omega)
    obtain ⟨h1, h2⟩ := main_nil_step hx h hcs hnil
    exact (not_guard_nil h1 h2 hG).elim

set_option maxRecDepth 10000 in
/-- **A step of `@put`** keeps `GpAt`: `inttoptr` binds a local, the `store` writes `%p`'s bytes
into `@gp`'s slot, and `ret void` frees the empty frame and resumes `@main` at the `load` with
those bytes. -/
theorem gpAt_put_step {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hI : Guard x → GpAt x)
    (h : VStep6 (lower cgP) F x y) {cl : VCaller} (hcs : x.callers = [cl]) {k : Nat}
    (hk : x.top.code = cgPutB0.blk_code.drop k) : GpAt y := by
  obtain ⟨hv, -⟩ := vstep_of6 hx h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, -⟩ := cg_facts
  obtain ⟨ag, aid, hC, -, hX⟩ := hI (.inl (by rw [hcs]; simp))
  obtain ⟨hfr, hkV, hBy⟩ := hX cl hcs
  rcases k with _ | _ | k
  · -- `%p = inttoptr i64 %x to ptr`
    have hk' := hk; rw [hg] at hk'; simp only [List.drop_zero] at hk'
    obtain ⟨htop, hcl, hr, hl⟩ := Equiv.Whole.RunHypG8csF6State.step_instr hv hk' rfl
    obtain ⟨i, hi⟩ := (reach_g8cgInvP hx).1 (by rw [hk]; rfl)
    have hs := (RunHypF3Reach.RunsTo.det hr
      (Equiv.Whole.F6Mutations.inttoptr_step F pId (locE xId) mdI x.top.va x.st i hi)).2
    have hlog : y.log = x.log := hl
    have hyc : y.top.code = cgPutB0.blk_code.drop 1 := by rw [htop, hg]; rfl
    refine ⟨ag, aid, by rw [hs, hlog]; exact hC, fun h => ?_, fun cl' hcl' => ?_⟩
    · have := congrArg List.length (hyc.symm.trans h)
      rw [List.length_drop, put_len, len_drop] at this; omega
    · rw [hcl, hcs, List.cons.injEq] at hcl'
      obtain ⟨rfl, -⟩ := hcl'
      refine ⟨by rw [hs]; exact hfr, hkV, fun h => ?_⟩
      rw [hyc, hg] at h; simp at h
  · -- `store ptr %p, ptr @gp`
    have hk' := hk; rw [hg] at hk'; simp only [List.drop] at hk'
    obtain ⟨htop, hcl, hr, hl⟩ := Equiv.Whole.RunHypG8csF6State.step_instr hv hk' rfl
    obtain ⟨A, pr, hA, -, -⟩ := (reach_g8cgInvP hx).2 hk
    obtain ⟨hgl, h0, h8, hd, hn, hpv, ho⟩ := hC
    have hs := store_gp hgl ho hA hr
    have hlog : y.log = x.log := hl
    have hyc : y.top.code = [] := by rw [htop]
    have hb := gp_ptrBytes_store x.st ag aid (A, pr)
    refine ⟨ag, aid, ?_, fun h => ?_, fun cl' hcl' => ?_⟩
    · rw [hs, hlog]
      exact ⟨hgl, h0, h8, hd, hn, hpv, fun i hi => ⟨_, hb i hi⟩⟩
    · rw [hyc] at h
      have := congrArg List.length h
      rw [len_drop] at this; simp at this
    · rw [hcl, hcs, List.cons.injEq] at hcl'
      obtain ⟨rfl, -⟩ := hcl'
      exact ⟨by rw [hs]; exact hfr, hkV, fun _ => ⟨_, _, by rw [hs]; exact hb⟩⟩
  · -- `ret void`
    have hnil : x.top.code = [] := by rw [hk, hg]; simp
    obtain ⟨-, b', hb', -, hterm⟩ : InDef cgPutDf x.top := by
      rcases cg_twoFrame hx with ⟨hcs', -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · rw [hcs] at hcs'; cases hcs'
      · exact hG
    have hbl : blks (df_instrs cgPutDf) = [cgPutB0] := cg_facts.2.2.2.2.2.2.2.2.1
    rw [hbl] at hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    subst hb'
    obtain ⟨iid, mdT, hT⟩ := put_term
    rw [hT] at hterm
    rcases Equiv.Whole.RunHypG8csF6State.step_nil hv hnil with ⟨-, tgt, b, s', ht, -⟩ |
        ⟨cl', cs, hcl', hycl, hytop, hylog, v, s2, fm, ht, hf, hkr⟩
    · rw [hterm] at ht; exact (Equiv.Whole.RunHypG8csF6State.retv_not_jump ht).elim
    · rw [hcs, List.cons.injEq] at hcl'
      obtain ⟨rfl, rfl⟩ := hcl'
      rw [hterm] at ht
      have hs2 := Equiv.Whole.RunHypG8csF6State.retv_term_st ht
      subst hs2
      have hfm : fm = [] := by
        rw [hfr] at hf; exact ((Framestack.Snoc.inj hf).2).symm
      subst hfm
      obtain ⟨md, hmd, hkV'⟩ := hkV
      rw [hkV'] at hkr
      have hys := (RunHypF3Reach.RunsTo.det hkr
        (Equiv.Whole.RunHypG8csF6State.callPost_void F 0 _ md hmd v _)).2
      have hres := cg_resume_pc hx hcs
      obtain ⟨pp, ow, hbytes⟩ := hBy hnil
      refine ⟨ag, aid, by rw [hys, hylog]; exact hC, fun _ => ⟨pp, ow, by rw [hys]; exact hbytes⟩,
        fun cl h => by rw [hycl] at h; cases h⟩

/-- **One F6 step keeps `Guard → GpAt`.** -/
theorem gpAt_step {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hI : Guard x → GpAt x)
    (h : VStep6 (lower cgP) F x y) : Guard y → GpAt y := by
  intro hG
  rcases cg_frames hx with ⟨hcs, hc | ⟨k, hk⟩⟩ | ⟨cl, hcs, k, hk⟩
  · obtain ⟨h1, h2⟩ := main_nil_step hx h hcs hc
    exact (not_guard_nil h1 h2 hG).elim
  · exact gpAt_main_step hx hI h hcs hk hG
  · exact gpAt_put_step hx hI h hcs hk

theorem gpAt_steps {F : FTab} {x y : VPos} (hx : Reach6 cgP F x) (hI : Guard x → GpAt x)
    (h : VSteps6 (lower cgP) F x y) : Guard y → GpAt y := by
  induction h with
  | refl => exact hI
  | step h1 _ ih => exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _))) (gpAt_step hx hI h1)

/-! ### `GpAt` at `@main`'s entry, then along the run -/

set_option maxRecDepth 100000 in
/-- **Every reached position of g8_callee_global satisfies `Guard → GpAt`.** At `@main`'s entry,
`@gp`'s entry in the allocation table (`interpreter_main_entry_runs6`'s `AInv`, tied to `PinF4`'s
state by `vpre_det`) gives its slot: positive, aligned to 8, owned by an issued id, below
`lowBound < 100` (`entryPin4_F6`'s keys); the varargs block keeps its bytes (`ownPres_va`). -/
theorem reach_gpAt {F : FTab} {x : VPos} (h : Reach6 cgP F x) : Guard x → GpAt x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 cgP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine gpAt_steps hR0 (fun _ => ?_) hs
  obtain ⟨hdf, hgl, -, -, hfM, hargs, hnP, hnM, -⟩ := cg_facts
  have hglob : (lower cgP).m_globals = [cgGp] := by rw [lower_cg, hgl]
  have hdefs : (lower cgP).m_definitions = [cgPutDf, cgMainDf] := by rw [lower_cg, hdf]
  have hba : mcfg_block_addresses (lower cgP) = [] := by rw [lower_cg]; decide +kernel
  have hni : ∀ d ∈ (lower cgP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_cg]; decide +kernel
  have hnd : (((lower cgP).m_declarations ++ (lower cgP).m_definitions.map df_prototype).map dc_name ++
      (lower cgP).m_globals.map (·.g_ident)).Nodup := by rw [lower_cg]; decide +kernel
  have hal : ∀ g ∈ (lower cgP).m_globals, g.g_alias = false := by rw [hglob]; decide +kernel
  have hv : ∀ g ∈ (lower cgP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
    rw [hglob]; decide +kernel
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_cg corrP_cg
  have hE :=
    Equiv.Whole.EntryF6VEntry.interpreter_main_entry_runs6 (link_all [cgP] []) (lower cgP)
      cgMainDf rfl hba hnd hni hal hv hgi (by rw [hdefs]; simp) hnM
  obtain ⟨F1, fv1, a1, s1, -, -, -, -, -, -, -, -, -, -, -, -, hA, s1', ra, rb⟩ := hE
  have hV1 : Equiv.Ops.MemInvInitF4.VPre (lower cgP) s1 := ⟨s1', a1, ra, rb⟩
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain rfl := GlueF4.vpre_det hV1 hV
  have hK := (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hV).1.choose_spec.keys
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hAl, hSt, rfl⟩ := he
  rw [lower_cg, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl
  · exact absurd (hnP ▸ hn) putName_ne_main
  rw [hfM] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args cgMainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hlb := lowBound_cg
  -- `@gp`'s table entry
  obtain ⟨hid, hty, -, -, -, -⟩ := cgGp_facts
  have hm : (gpId, ptrT) ∈
      Equiv.Ops.MainEntryF4.declTab ((lower cgP).m_declarations ++
        (lower cgP).m_definitions.map df_prototype) ++
      Equiv.Ops.MainEntryF4.globTab (lower cgP).m_globals := by
    rw [hglob]
    refine List.mem_append_right _ ?_
    simp [Equiv.Ops.MainEntryF4.globTab, hid, hty]
  obtain ⟨c', aid', hl', hpos, hali, hprv, how⟩ := hA.2.2.1 _ hm
  have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
    decide +kernel
  rw [hss] at how
  obtain ⟨mb7, hmb7⟩ := how 7 (by decide)
  have hlt := (hK _ _ hmb7).2
  simp only [Z.toInt_ofInt] at hlt
  have hpa : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment.toNat = 8 := by
    decide +kernel
  unfold Equiv.Ops.MainEntryF4.Aligned at hali
  rw [hpa] at hali
  have hdv : 8 ∣ c'.toInt.toNat := by
    rw [← hali]; exact LLVM2Lean.IR.alignTo_dvd _ _ (by decide)
  -- the varargs block: bytes kept, provenance `+ 1`
  obtain ⟨hkeep, -⟩ := Equiv.Whole.F6Mutations.ownPres_va _ hAl hSt
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hAl
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hSt
  injection hva with hva
  rw [← hva] at hS'
  have hp2 := Equiv.Whole.FnF4AggI64RunHypPtr0.store_prov σ1 _ _ _ _ hS'
  have hp1 : σ1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s1.1.state_provenance := by
    rw [← hσ1]; rfl
  have hp : σ2.state_provenance.toNat = s1.1.state_provenance.toNat + 1 := by
    rw [hp2, hp1]; exact Equiv.Bridge.Num.N_succ_toNat _
  refine ⟨c', aid', ⟨hl', by omega, by omega, by omega, rfl, ?_, ?_⟩, fun h => ?_, fun cl h => ?_⟩
  · show aid'.toNat ≤ σ2.state_provenance.toNat
    omega
  · intro j hj
    obtain ⟨mb, hmb⟩ := how j hj
    have h2 := hkeep _ _ hmb
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ2) _ = some (mb, some aid')
    revert h2
    cases read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (c'.toInt + j)) with
    | none => intro h2; cases h2
    | some b => intro h2; obtain ⟨b1, b2⟩ := b; cases h2; exact ⟨b1, rfl⟩
  · have := congrArg List.length h
    simp only [entryFrm, len_drop, main_len] at this
    omega
  · cases h

/-! ### `SlotG` at `@put`'s `store` and `@main`'s `load` -/

set_option maxRecDepth 10000 in
/-- `GpCore` gives `SlotG`: the global log of `@gp`'s id is its entry `⟨ag, 8, declAlign ptrT []⟩`
(the run's own log has none for it), and byte 0 makes the id live. -/
theorem slotG_of_core {x : VPos} {ag : Z} {aid : N} (h : GpCore x.st x.log ag aid) : SlotG x := by
  obtain ⟨hgl, h0, h8, -, hn, -, ho⟩ := h
  obtain ⟨mb, hmb⟩ := ho 0 (by decide)
  refine ⟨ag, aid, hgl, ⟨_, mb, hmb⟩, ?_, h0, h8⟩
  obtain ⟨-, hgs, -⟩ := cg_facts
  obtain ⟨hid, hty, -⟩ := cgGp_facts
  have hg' : Maps.lookup cgGp.g_ident (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))) := by rw [hid]; exact hgl
  simp only [GlueF4.logG, hn, Option.none_or, GlueF4.globalLogE, lower_cg, hgs, List.findSome?_cons,
    hg']
  simp [ptrOf, Equiv.Bridge.VPtr.aid?, hty]

theorem slotG_put_store {F : FTab} {x : VPos} (h : Reach6 cgP F x)
    (hc : x.top.code = cgPutB0.blk_code.drop 1) : SlotG x := by
  have hG : Guard x := by
    rcases cg_frames h with ⟨-, h0 | ⟨k, hk⟩⟩ | ⟨cl, hcs, -⟩
    · right; rw [hc] at *; rw [hc] at h0
      have := congrArg List.length h0
      rw [List.length_drop, put_len] at this; simp at this
    · exfalso
      have hpm := hc.symm.trans hk
      have := congrArg List.length hpm
      rw [List.length_drop, put_len, len_drop] at this
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, m1, m2, mdC, m4, m5, m6, hm⟩ := cg_facts
      have hk5 : k = 5 := by revert this; generalize k = n; intro this; omega
      subst hk5
      rw [hm, hg] at hpm
      simp at hpm
    · left; rw [hcs]; simp
  obtain ⟨ag, aid, hC, -⟩ := reach_gpAt h hG
  exact slotG_of_core hC

theorem slotG_main_load {F : FTab} {x : VPos} (h : Reach6 cgP F x)
    (hc : x.top.code = cgMainB0.blk_code.drop 3) : SlotG x := by
  obtain ⟨ag, aid, hC, -⟩ := reach_gpAt h (.inr (by rw [hc, len_drop]; decide))
  exact slotG_of_core hC

/-- `@gp`'s bytes at `@main`'s `load` are one pointer's (`G8cgPutSlot`'s second conjunct). -/
theorem gpBytes_main_load {F : FTab} {x : VPos} (h : Reach6 cgP F x)
    (hc : x.top.code = cgMainB0.blk_code.drop 3) :
    ∃ ag aid pp ow, Maps.lookup gpId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ag.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow) := by
  obtain ⟨ag, aid, hC, hB, -⟩ := reach_gpAt h (.inr (by rw [hc, len_drop]; decide))
  obtain ⟨pp, ow, hb⟩ := hB hc
  exact ⟨ag, aid, pp, ow, hC.1, hb⟩

/-- **`G8cgPutSlot` holds at every reached position.** -/
theorem g8cgPutSlot_of_reach {F : FTab} {x : VPos} (h : Reach6 cgP F x) : G8cgPutSlot x :=
  ⟨fun hc => hc.elim (slotG_put_store h) (slotG_main_load h), gpBytes_main_load h⟩

/-- **`RunHypF6` for g8_callee_global**, premise-free. -/
theorem runHypF6_g8cg : RunHypF6 cgP :=
  runHypF6_g8cg_of_putSlot fun _ _ h => g8cgPutSlot_of_reach h

end gp

end Equiv.Whole.RunHypG8cgF6State
