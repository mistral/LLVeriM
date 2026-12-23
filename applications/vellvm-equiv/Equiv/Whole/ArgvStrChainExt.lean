import Equiv.Whole.ArgvStrChainCallStep
import Equiv.Whole.ArgvStrStepCallBegin
import Equiv.Whole.CallLibF6
import Equiv.Whole.LibCallL4

/-!
# argc-drop C, case 4's `.external` suspend leaf

`extSuspend4 : ∀ p m, ExtSuspend4 p m (oracleOf6 p m "todo")`: at a related running frame whose head
is a call of an external declaration `d`, the machine step suspends the frame and leaves a pending call
of `d` at the same state, and `CallF6`'s `decl` arm holds there (`callF6_decl_intro`).

* `rets_beginCall_ext`: `beginCall` at an `.external d` callee returns only a target with code
  `.decl d`.
* `fnStep_call_ext` / `fnStep_call_err` / `machineT_of_fnStep`: the L step at such a call.
* `callSite_F6W` (with `declAttrsNil_F6W`, `modFacts_F6W`): `callSite_F6` and friends from
  `CorrWith` alone, plus the tail facts.
* `chainStep4 : ChainStep4 := chainStep4_of extSuspend4`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

section L
variable [Who]

/-- **`beginCall` at an external callee** returns only a pending call of that declaration. -/
theorem rets_beginCall_ext (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) {d : DeclId}
    (hcal : c.callee = .external d) :
    Rets (fun r : CallTarget ⊕ Val => ∃ t, r = .inl t ∧ t.code = .decl d)
      (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only at hcal
  subst hcal
  unfold beginCall
  simp only [Callee.resolve, pure_bind]
  refine Rets.bind_of (Q := fun r : Code ⊕ String => ∀ code, r = .inl code → code = .decl d) ?_ ?_
  · refine Rets.bind fun _ => ?_
    split
    · exact Rets.pure fun _ h => by cases h; rfl
    · exact Rets.pure fun _ h => by cases h
  · intro r hr
    cases r with
    | inr why => exact Rets.bind fun _ => Rets.bind fun _ => Rets.throw _
    | inl code =>
      obtain rfl := hr code rfl
      dsimp only
      repeat' (first
        | (with_reducible refine Rets.pure ?_); exact ⟨_, rfl, rfl⟩
        | exact Rets.throw _
        | (unfold unsupported; exact Rets.throw _)
        | with_reducible refine Rets.bind fun _ => ?_
        | split
        | (dsimp only; done)
        | (dsimp only))

end L

section L
variable [Who]

/-- **`fnStep` at a call of an external declaration**, once `beginCall` returned the target `t`
(code `.decl d`) at the kept state: the frame is suspended as `fc` (same `fn`/`blk`/`pc`/`env`) at the
same state; a `tail` call hides the frame's stack (`hhide`, an empty top frame). -/
theorem fnStep_call_ext {o : Orc} {m : Module} {fr : FnFrame} {caller : Func} {b : Block}
    {c : Call} {t : CallTarget} {d : DeclId} {dc : Decl} {s : St}
    (hf : m.funcs[fr.fn]? = some caller) (hb : caller.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c))
    (hbc : (beginCall {} m caller fr.env c : M (CallTarget ⊕ Val)).run o s = .ret [] (.ok (.inl t), s))
    (htc : t.code = .decl d) (hdc : m.decls[d]? = some dc)
    (hcb : caller.paramAttrs.all (·.byval.isNone) = true)
    (hhide : (c.tail == .tail || c.tail == .musttail) = true → s.setMem (s.hideMem true) = s) :
    ∃ fc : FnFrame, (fnStep {} m fr : M StepRes).run o s = .ret [] (.ok (.inr (.inr (t, .fn fc))), s) ∧
      fc.fn = fr.fn ∧ fc.blk = fr.blk ∧ fc.pc = fr.pc ∧ fc.env = fr.env := by
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  rw [run_bind_ret hbc]
  have hra : (CallTarget.retAttrs m t : M _) = pure dc.retAttrs := by
    simp only [CallTarget.retAttrs, htc, Code.retAttrs, Equiv.Whole.LibCallL4.decl?_of hdc, pure_bind]
  cases htl : (c.tail == .tail || c.tail == .musttail)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hra, pure_bind]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    rw [run_bind_ret (Equiv.Sim.L.run_hideFrame hcb s), hhide htl, hra, pure_bind]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- `fnStep` at a call whose `beginCall` fails fails the same way. -/
theorem fnStep_call_err {o : Orc} {m : Module} {fr : FnFrame} {caller : Func} {b : Block}
    {c : Call} {s s' : St} {e : Outcome}
    (hf : m.funcs[fr.fn]? = some caller) (hb : caller.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c))
    (hbc : (beginCall {} m caller fr.env c : M (CallTarget ⊕ Val)).run o s = .ret [] (.error e, s')) :
    (fnStep {} m fr : M StepRes).run o s = .ret [] (.error e, s') := by
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  exact SemM.run_bind_error hbc

end L

/-- One machine step of a running function frame, from its `fnStep` run. -/
theorem machineT_of_fnStep {o : Orc} {m : Module} {fr : FnFrame} {st : List CallFrame} {s s' : St}
    {r : Except Outcome StepRes}
    (h : (haveI : Who := Who.main; (fnStep {} m fr : M StepRes).run o s) = .ret [] (r, s')) :
    machineT {} m o (.exec (.fn fr) st, s) = .ret [] (route (Except.map (FVM.execK st) r, s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  rw [h]; rfl

section Static
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL)

/-- `declAttrsNil_F6` from `CorrWith` alone (`ChainCtx` gives no `ProtoRel`). -/
theorem declAttrsNil_F6W {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) :
    DeclAttrsNilL m := by
  have hdo := Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hok := List.all_eq_true.1 hdo vd (List.mem_filter.1 hvd).1
  refine ⟨Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok, ?_⟩
  have hnil : vd.dc_param_attrs.1 = [] := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.1.1.1.2
  have h2 := hr.2.1
  rw [hnil] at h2
  exact Equiv.Corr.PAttrRel.nil_eq h2

/-- `modFacts_F6` from `CorrWith` alone. -/
theorem modFacts_F6W {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (g : FnId) (fn : Func) (hg : m.funcs[g]? = some fn) :
    (∀ x ∈ fn.paramAttrs, x = {}) ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false := by
  obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d' (List.mem_of_getElem? hd')
  refine ⟨fun a ha => ?_, hR'.retAttrs_empty hpa0, hR'.va⟩
  have h := hR'.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h
  simpa using h a ha

/-- `callSite_F6` from `CorrWith` alone, plus the call's tail facts (no `musttail`; `tail` only in a
function without `alloca`, `callOkD5`'s `ANN_tail`) and an `.external` callee's declaration. -/
theorem callSite_F6W {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) :
    c.attrs = {} ∧ c.retAttrs = {} ∧ (∀ a ∈ c.args, a.attrs = {} ∧ OpdPlain a.val) ∧
      c.tail ≠ .musttail ∧ (c.tail = .tail → Equiv.Corr.hasAllocaL fn = false) ∧
      (∀ d, c.callee = .external d → ∃ dc, m.decls[d]? = some dc) := by
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hC =>
  obtain ⟨s, hfe, -, hCe, -, hA, -, -, -, hfaR, hrs, -, -, htail⟩ := hC
  subst hfe
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci := List.mem_of_getElem? hcode
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts
    (Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvb hci ⟨_, _, _, _, rfl⟩)
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hparts.annsOk
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hA ?_
    have hFa := hparts.argsOk
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨-, hat, -⟩ := Equiv.Sim.Call.ArgsRel.attrs hA hpa0
  rw [Equiv.Sim.Call.ann_fun_attributes_tail anns hann'] at hfaR
  rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hann'] at hrs
  refine ⟨Equiv.Corr.FnAttrRel.nil_call_eq hfaR, hrs.nil_eq.1,
    fun a ha => ⟨by simpa using List.all_eq_true.1 hat a ha, argsRel_opdPlain hA a ha⟩,
    htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann', fun ht => ?_, fun d' hd' => ?_⟩
  · have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hparts.annsOk with h | ⟨_, h⟩ | h
      · rw [htail, ht] at h; cases h
      · exact h
      · rw [htail, ht] at h; cases h
    cases h : Equiv.Corr.hasAllocaL fn
    · rfl
    · rw [Equiv.Corr.hasAllocaL_le hR.blocks h] at hha; cases hha
  · rw [hd'] at hCe
    cases hCe with
    | external hdc _ => exact ⟨_, hdc⟩

end Static

/-- **Case 4's `.external` suspend leaf**. The call site is plain
(`callSite_F6W`), so `beginCall` keeps the state (`sk_beginCall`) and, not failing (the step
continues), returns a target of code `.decl d` (`rets_beginCall_ext`); a `tail` call is in a function
without `alloca`, whose top frame is empty (`FramesF3`), so the hide keeps the state. The suspended
frame `fc` has `fr`'s `fn`/`blk`/`pc`/`env`, and `CallF6`'s `decl` arm is `callF6_decl_intro` at
`FrameF6At`'s own segment and `MidF6R`. -/
theorem extSuspend4 : ∀ p m, ExtSuspend4 p m (Equiv.Whole.F6.oracleOf6 p m "todo") := by
  intro p m ws F genv μ sb x lk fr st s c' d y' l' hCtx hFr hAF hhd hce hstep
  letI : Who := Who.main
  obtain ⟨hCW, hp, -, -, -, -⟩ := hCtx
  obtain ⟨cv, cl, isp, hLS, hfn, hlen, hMid⟩ := hFr
  have hMid0 := hMid
  obtain ⟨-, dd, w, hH, -, -, -, hM, -⟩ := hMid0
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, -, -, -, -, -, -, -, -, -, hFL, -⟩ := hM
  have hf' : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some (.call c') := by
    simpa [headInst, hf', hb] using hhd
  obtain ⟨hsa, hsr, harg, hmt, htA, hdx⟩ := callSite_F6W hp hCW hf' hb hi
  obtain ⟨dc, hdc⟩ := hdx d hce
  have hcb := Equiv.Whole.CallLibF6.hcb_of_inF6 hp hH.2.2.2.1 (List.mem_of_getElem? hH.2.1)
  have hhide : (c'.tail == .tail || c'.tail == .musttail) = true → s.setMem (s.hideMem true) = s := by
    intro h
    have ht : c'.tail = .tail := by
      cases htk : c'.tail <;> simp_all
    exact Equiv.Whole.CallGlue.hide_of_topFrameEmpty (hFL.2.2.2.2.2.2 cl.fn hH.1 (htA ht)) true
  obtain ⟨r, hr⟩ := (sk_beginCall (sb := sb) (o := Equiv.Whole.F6.oracleOf6 p m "todo") {} m (declAttrsNil_F6W hp hCW) (modFacts_F6W hp hCW) cl.fn fr.env
    c' hsa hsr harg (.inr ⟨d, hce⟩)).2 (Equiv.Whole.F6.oracleOf6 p m "todo") s
  have hRt := rets_beginCall_ext {} m cl.fn fr.env c' hce
  rcases r with e | r
  · have h1 := machineT_of_fnStep (st := st) (fnStep_call_err hf' hb hi hr)
    rw [h1] at hstep
    cases hstep
  obtain ⟨t, rfl, htc⟩ := hRt _ _ _ _ _ hr
  obtain ⟨fc, hfs, hfc1, hfc2, hfc3, hfc4⟩ := fnStep_call_ext hf' hb hi hr htc hdc hcb hhide
  have h1 := machineT_of_fnStep (st := st) hfs
  rw [h1] at hstep
  injection hstep with _ hy
  injection hy with hy
  subst hy
  refine ⟨t, fc, cv, cl, rfl, htc, hLS, ?_⟩
  refine callF6_decl_intro htc (hfn.trans hfc1.symm) (hlen.trans hfc3.symm)
    (by unfold headInst at hhd ⊢; rw [hfc1, hfc2, hfc3]; exact hhd) hce ?_ ?_
  · rw [hfc4]; exact hr
  · rw [hfc2, hfc4]; exact hMid

/-- **Case 4 of chain invariant C**, with its `.external` leaf discharged. -/
theorem chainStep4 : ChainStep4 := chainStep4_of extSuspend4

end Equiv.Whole.ArgvStrEq
