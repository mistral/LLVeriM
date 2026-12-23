import Equiv.Whole.RunHypG8retF6
import Equiv.Whole.F6TypingProof
import Equiv.Whole.RelF4Walk

/-!
# `RunHypF6` for g8_ret along the run (`G8State` discharged)

`RunHypG8retF6.runHypF6_g8ret_of_state` reduces
`RunHypF6 g8retP` to `G8State` at every `Reach6 g8retP` position. This file proves that premise,
so `runHypF6_g8ret : RunHypF6 g8retP` has no hypothesis.

**Route.** A separate state invariant `G8Inv` (`G8State`'s two facts plus "`%a` is a pointer" at
`drop 1`), closed under one `VStep6` from a reached position (`g8Inv_step`). It does not change
`ReachTwoFrameF6`'s `TwoFrameInv`/`TwoFrameHyp`, and it is not a third reach: the step lemma
uses the existing `g8ret_twoFrame`, `g8ret_shape` and `g8ret_resume_pc` to show that only an
instruction step lands on `@main`'s first three code suffixes (`step_into`):
- a call enters `@g`, whose code has length at most 1;
- a jump goes from `@main`'s entry to `%yes`/`%no` (empty code; `F6Typing.jump_succ`), and the
  other blocks end in `ret`;
- a return resumes the caller at `drop 3` (`g8ret_resume_pc`);
- g8_ret has no declaration and no intrinsic head, so there is no library step.

Then:
- (i) at `mainB0.blk_code`: only the entry position has that code (a step would need a longer
  predecessor), and there `keysBelow_of_vpre` and `keysBelow_va` give keys below
  `lowBound + 13 < 2^20`;
- `drop 1`: the `alloca` binds a pointer (`alloca_step`, `RunsTo.det`);
- (ii) at `drop 2`: `%x = ptrtoint %a to i64` binds an `i64` (`ptrtoint_local_step`).
-/

namespace Equiv.Whole.RunHypG8retF6State
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypG8retF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (pId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 10000 in
theorem main_term : ∃ iid dt e l1 l2 md, mainB0.blk_term = ((iid, TERM_Br (dt, e) l1 l2), md) ∧
    RM.find l1 (ocfg_map (blks (df_instrs mainDf))) = some yesB ∧
    RM.find l2 (ocfg_map (blks (df_instrs mainDf))) = some noB := by
  refine ⟨_, _, _, _, _, _, by unfold mainB0 mainDf g8retV; rfl, ?_, ?_⟩
  · unfold yesB mainDf g8retV; rfl
  · unfold noB mainDf g8retV; rfl

set_option maxRecDepth 10000 in
theorem yes_term : ∃ iid dt e md, yesB.blk_term = ((iid, TERM_Ret (dt, e)), md) :=
  ⟨_, _, _, _, by unfold yesB mainDf g8retV; rfl⟩

set_option maxRecDepth 10000 in
theorem no_term : ∃ iid dt e md, noB.blk_term = ((iid, TERM_Ret (dt, e)), md) :=
  ⟨_, _, _, _, by unfold noB mainDf g8retV; rfl⟩

set_option maxRecDepth 10000 in
theorem main_termOk : Equiv.Corr.termOkD5 [] mainB0.blk_term.1.2 = true := by
  unfold mainB0 mainDf g8retV; decide +kernel


/-! ## The code lengths -/

set_option maxRecDepth 10000 in
theorem main_len : mainB0.blk_code.length = 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, mdC, m4, m5, -, hm⟩ := g8_facts
  rw [hm]; rfl

set_option maxRecDepth 10000 in
theorem g_len : gB0.blk_code.length = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdT, hg, -⟩, -⟩ := g8_facts
  rw [hg]; rfl

theorem shape_len_le {x : VPos} (h : G8Shape x) : x.top.code.length ≤ 5 := by
  rcases h with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
  · simp
  · rw [List.length_drop, main_len]; omega
  · rw [List.length_drop, g_len]; omega

theorem shape_len5 {x : VPos} (h : G8Shape x) (hl : x.top.code.length = 5) :
    x.top.code = mainB0.blk_code := by
  rcases h with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h] at hl ⊢
  · simp at hl
  · rw [List.length_drop, main_len] at hl
    obtain rfl : k = 0 := by omega
    rfl
  · rw [List.length_drop, g_len] at hl; omega

theorem shape_len4 {x : VPos} (h : G8Shape x) (hl : x.top.code.length = 4) :
    x.top.code = mainB0.blk_code.drop 1 := by
  rcases h with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h] at hl ⊢
  · simp at hl
  · rw [List.length_drop, main_len] at hl
    obtain rfl : k = 1 := by omega
    rfl
  · rw [List.length_drop, g_len] at hl; omega

theorem len_drop (j : Nat) : (mainB0.blk_code.drop j).length = 5 - j := by
  rw [List.length_drop, main_len]

/-! ## The invariant -/

/-- **The state invariant of g8_ret**: `G8State`'s two facts, and, at `%x = ptrtoint`, `%a` is
a pointer (what the `ptrtoint` needs to type `%x` as `i64`). -/
def G8Inv (x : VPos) : Prop :=
  (x.top.code = mainB0.blk_code →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (x.top.code = mainB0.blk_code.drop 1 →
    ∃ a, Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a))) ∧
  (x.top.code = mainB0.blk_code.drop 2 →
    ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)))

set_option maxRecDepth 10000 in
/-- No head of g8_ret is one of Vellvm's intrinsics. -/
theorem libIntr_none {x : VPos} (h : G8Shape x) {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) : GlueF4.libIntr? i = none := by
  rcases g8_heads h with h | ⟨m, c', h, -⟩ | ⟨m, c', h⟩ | ⟨m, c', h, -⟩ | ⟨m, c', h⟩ | ⟨m, c', h⟩ | ⟨m, c', h⟩ <;>
    rw [h] at hc <;> simp only [List.cons.injEq, reduceCtorEq] at hc
  all_goals obtain ⟨rfl, -⟩ := hc
  all_goals first | rfl | simp [GlueF4.libIntr?, hni_g]

set_option maxRecDepth 10000 in
/-- **Only an instruction step reaches `@main`'s first three code suffixes.** A call enters
`@g` (code of length at most 1), a jump goes to `%yes` or `%no` (empty code), a return resumes at
`drop 3`, and g8_ret makes no library call. -/
theorem step_into {F : FTab} {x y : VPos} (hx : Reach6 g8retP F x)
    (h : VStep6 (lower g8retP) F x y) (hy : (5 - 2 : Nat) ≤ y.top.code.length) :
    ∃ i c, x.top.code = i :: c ∧ y.top.code = c ∧
      RunsTo F (denote_instr i x.top.va) x.st () y.st := by
  have hRy : Reach6 g8retP F y := Equiv.Whole.F6Mutations.Reach6.steps hx (.step h (.refl _))
  have hdecl : (lower g8retP).m_declarations = [] := by rw [lower_g8ret]; decide +kernel
  obtain ⟨hdefs, -, -, -, -, -, -, -, hgb, hbl, hyc, hnc, ⟨mdI, mdT, hg, hgt⟩, -⟩ := g8_facts
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, -⟩ | ⟨hl, hok⟩
  · cases hv with
    | instr fr i c cs s s' log log' hc _ hr _ => exact ⟨i, c, hc, rfl, hr⟩
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi =>
      exfalso
      rcases g8ret_twoFrame hRy with ⟨hcs, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · cases hcs
      · obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
        rw [hgb] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        rw [hk, List.length_drop, g_len] at hy; omega
    | jump fr cs s s' s'' log tgt b hc ht hb _ =>
      exfalso
      have hcode : b.blk_code.length ≥ 3 := hy
      rcases g8ret_twoFrame hx with ⟨-, hM⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · obtain ⟨hmap, b', hb', -, hterm⟩ := hM
        rw [hbl] at hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl | rfl
        · obtain ⟨iid, dt, e, l1, l2, md, hT, h1, h2⟩ := main_term
          have hsucc := F6Typing.jump_succ (gl := []) (by have e : fr.term = mainB0.blk_term := hterm; rw [e]; exact main_termOk) ht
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
        rw [hterm, hgt] at ht; exact RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
    | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
      exfalso
      rcases g8ret_twoFrame hx with ⟨hcs, -⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs, -⟩
      · cases hcs
      · simp only [List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        have h3 := g8ret_resume_pc hx rfl
        have : c.frm.code.length ≥ 3 := hy
        rw [h3, len_drop] at this; omega
  · exfalso
    cases hl with
    | intr fr i c cs s s' log log' n hc hn _ _ =>
      rw [libIntr_none (g8ret_shape hx) hc] at hn; cases hn
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hni _ _ =>
      have := hok i c hc hni
      rw [GlueF4.libIO?_nil hdecl] at this; cases this

set_option maxRecDepth 10000 in
/-- **One F6 step keeps `G8Inv`**: `%a`'s `alloca` binds a pointer, and `%x = ptrtoint` of it
binds an `i64`; no step re-enters `@main`'s entry block. -/
theorem g8Inv_step {F : FTab} {x y : VPos} (hx : Reach6 g8retP F x) (hI : G8Inv x)
    (h : VStep6 (lower g8retP) F x y) : G8Inv y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, mdC, m4, m5, -, hm⟩ := g8_facts
  have hS := g8ret_shape hx
  refine ⟨fun hy => ?_, fun hy => ?_, fun hy => ?_⟩
  · exfalso
    obtain ⟨i, c, hc, hyc, -⟩ := step_into hx h (by rw [hy, main_len]; omega)
    have := shape_len_le hS
    rw [hc, List.length_cons, ← hyc, hy, main_len] at this; omega
  · obtain ⟨i, c, hc, hyc, hr⟩ := step_into hx h (by rw [hy, len_drop]; omega)
    have h5 : x.top.code = mainB0.blk_code := shape_len5 hS (by rw [hc, List.length_cons, ← hyc, hy, len_drop])
    rw [h5, hm] at hc
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have he : Vellvm.Semantics.Attributes.explicit_alignment [al4] = some 4 := rfl
    have hAl := Equiv.Whole.RunHypF3Reach.alloca_al i32 4 x.st.1 rfl
    rw [← he] at hAl
    have hr' : RunsTo F _ x.st () _ := Equiv.Whole.RunHypF3Reach.alloca_step F aId i32 [al4] m1 x.top.va rfl x.st _ _ hAl
    rw [(RunHypF3Reach.RunsTo.det hr hr').2]
    exact ⟨_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩
  · obtain ⟨i, c, hc, hyc, hr⟩ := step_into hx h (by rw [hy, len_drop]; omega)
    have h4 : x.top.code = mainB0.blk_code.drop 1 :=
      shape_len4 hS (by rw [hc, List.length_cons, ← hyc, hy, len_drop])
    obtain ⟨a, ha⟩ := hI.2.1 h4
    rw [h4, hm] at hc
    simp only [List.drop, List.cons.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    obtain ⟨n, hr'⟩ := Equiv.Whole.F6Mutations.ptrtoint_local_step F xId aId m2 x.top.va x.st a ha
    rw [(RunHypF3Reach.RunsTo.det hr hr').2]
    exact ⟨_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩

theorem g8Inv_steps {F : FTab} {x y : VPos} (hx : Reach6 g8retP F x) (hI : G8Inv x)
    (h : VSteps6 (lower g8retP) F x y) : G8Inv y := by
  induction h with
  | refl => exact hI
  | step h1 _ ih => exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _))) (g8Inv_step hx hI h1)

set_option maxRecDepth 100000 in
/-- **Every reached position of g8_ret satisfies `G8Inv`.** At `@main`'s entry, Vellvm's keys are
below `lowBound + 13 < 2^20` (`keysBelow_of_vpre`, then the varargs block, `keysBelow_va`). -/
theorem reach_g8Inv {F : FTab} {x : VPos} (h : Reach6 g8retP F x) : G8Inv x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 g8retP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine g8Inv_steps hR0 ?_ hs
  obtain ⟨hdf, -, -, -, hfM, hargs, hnG, -⟩ := g8_facts
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_g8ret, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl
  · exact absurd (hnG ▸ hn) gName_ne_main
  rw [hfM] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args mainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hba : mcfg_block_addresses (lower g8retP) = [] := by rw [lower_g8ret]; decide +kernel
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_g8ret hba hV
  have hlb := lowBound_g8
  have hK' := Equiv.Whole.F6Mutations.keysBelow_va
    (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS
  refine ⟨fun _ => ⟨_, by omega, by omega, hK'⟩, fun h => ?_, fun h => ?_⟩
  · have := congrArg List.length h
    simp only [entryFrm, len_drop, main_len] at this
    omega
  · have := congrArg List.length h
    simp only [entryFrm, len_drop, main_len] at this
    omega

/-- **`G8State` holds at every reached position of g8_ret.** -/
theorem g8State_of_reach {F : FTab} {x : VPos} (h : Reach6 g8retP F x) : G8State x :=
  let hI := reach_g8Inv h
  ⟨hI.1, hI.2.2⟩

/-- **`RunHypF6` for g8_ret**, with no premise. -/
theorem runHypF6_g8ret : RunHypF6 g8retP :=
  runHypF6_g8ret_of_state fun _ _ h => g8State_of_reach h

end Equiv.Whole.RunHypG8retF6State
