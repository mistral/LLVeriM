import Equiv.Whole.StartLinkRoomUCall
import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.ArgvStrChainExt

/-!
# Case 4 (call): the external arm

For `ArgvStrEq.extSuspend4` (ArgvStrChainExt.lean), for the chain `ChainF4` of
`reachL_lockPairAt_stmt` (`StartLinkRoomULock`), at an arbitrary oracle `o`. At a running frame `fr`
related by `MidBlockF4At … fr.blk b isp isr fr.env s` (`isp.length = fr.pc`, `cl.f = fr.fn`) whose
head is a call `c'` of an external declaration `d`, the continuing machine step makes no event, keeps
the state and suspends the frame as `fc` (same `fn`/`blk`/`pc`/`env`), leaving a pending call `t` of
code `.decl d` whose `beginCall` returned `t` at the same state. These are the data of the F4 call
clause's `decl` arm (F6 `CallF6`'s, `callF6_decl_iff`), and the suspended caller's `decl` arm
(`CallerAt4`: `x1 = xc`, `fr = fc` and the `lkc` tie, `ArgvStrEq.linkSeg_congr`) is immediate.

* `declAttrsNilL_F4W`, `modFacts_F4W`: `sk_beginCall`'s module facts from `CorrWith` and
  `f4frD?` (F6 `declAttrsNil_F6W`, `modFacts_F6W`).
* `callSite_F4W`: the call site's facts from `callOkD4` (F6 `callSite_F6W`): no attributes, plain
  arguments, no `musttail`, `tail` only in a function without `alloca`, an `.external` callee is a
  declaration of the module.
* `chainStep4F4_ext_core`: case 4's external arm at the frame shape (the
  `chainStep4F4_call_core` layout).
* `chainStep4Ext4`: `StartLinkRoomUChain.ChainStep4Ext4` (`StartLinkRoomUChain.lean`),
  case 4's external arm, from `chainStep4F4_ext_core`: `CallF4c`'s `decl` arm and `CallerAt4`'s `decl`
  arm over the unchanged stack (F6 `chainStep4_ext`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.StartLinkRoomUExt

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF4 (MidBlockF4At InvF4)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL)
open Equiv.Whole.ArgvStrEq (headInst sk_beginCall rets_beginCall_ext fnStep_call_ext fnStep_call_err
  machineT_of_fnStep argsRel_opdPlain OpdPlain Link LinkSeg)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Static
variable {q : Vellvm.Syntax.CFG.mcfg dtyp} {ws : List FnWit} {m : Module} {frD : Bool}

/-- **No declaration attribute** in a related F4 module (F6 `declAttrsNil_F6W`). -/
theorem declAttrsNilL_F4W (hC : CorrWith ws q m) (hD : Equiv.Corr.f4frD? frD q = true) :
    DeclAttrsNilL m := by
  intro dc hdc
  obtain ⟨d, hd⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hdc)
  obtain ⟨vd, -, hr, hok⟩ := Equiv.Sim.HeapDeclF4.declRel_of_mem hC hD hd
  refine ⟨Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok, ?_⟩
  have hnil : vd.dc_param_attrs.1 = [] := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.1.1.1.2
  have h2 := hr.2.1
  rw [hnil] at h2
  exact Equiv.Corr.PAttrRel.nil_eq h2

/-- **No function attribute, no varargs** in a related F4 module (F6 `modFacts_F6W`). -/
theorem modFacts_F4W (hC : CorrWith ws q m) (hD : Equiv.Corr.f4frD? frD q = true)
    (g : FnId) (fn : Func) (hg : m.funcs[g]? = some fn) :
    (∀ x ∈ fn.paramAttrs, x = {}) ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false := by
  obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨hpa0, hpa1, -⟩ := Equiv.Whole.RelF4.inF4D_hA hD d' (List.mem_of_getElem? hd')
  refine ⟨fun a ha => ?_, hR'.retAttrs_empty hpa0, hR'.va⟩
  have h := hR'.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h
  simpa using h a ha

/-- **A call site of a related F4 module** (F6 `callSite_F6W`, from `callOkD4`): no function or
return attribute, plain arguments without attributes, no `musttail`, `tail` only in a function
without `alloca`, and an `.external` callee is a declaration of the module. -/
theorem callSite_F4W (hC : CorrWith ws q m) (hD : Equiv.Corr.f4frD? frD q = true)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) :
    c.attrs = {} ∧ c.retAttrs = {} ∧ (∀ a ∈ c.args, a.attrs = {} ∧ OpdPlain a.val) ∧
      c.tail ≠ .musttail ∧ (c.tail = .tail → Equiv.Corr.hasAllocaL fn = false) ∧
      (∀ d, c.callee = .external d → ∃ dc, m.decls[d]? = some dc) := by
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hCR =>
  obtain ⟨s, hfe, -, hCe, -, hA, -, -, -, hfaR, hrs, -, -, htail⟩ := hCR
  subst hfe
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci := List.mem_of_getElem? hcode
  have hparts := Equiv.Corr.callOkD4_parts
    (Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hci ⟨_, _, _, _, rfl⟩)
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

/-- **Case 4, the `.external` suspend arm, core** (F6 `extSuspend4`'s proof at the F4 frame shape):
at a running frame `fr` related by `MidBlockF4At` whose head is a call `c'` of an external
declaration `d`, the continuing machine step makes no event, keeps the state and suspends the frame
as `fc` (`fr`'s `fn`/`blk`/`pc`/`env`), leaving a pending call `t` of code `.decl d`; `beginCall`
returned `t` at the same state. -/
theorem chainStep4F4_ext_core (q : Vellvm.Syntax.CFG.mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {frD : Bool} (hD : Equiv.Corr.f4frD? frD q = true)
    (hL : Equiv.Corr.bodyL4? frD m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : FnFrame} {st : List CallFrame} {b : Block} {isp isr : List Inst} {s : St}
    {c' : LLVM2Lean.IR.Call} {dd : DeclId} {l : List Event} {y' : MCfg}
    (hH : HeadF1 q ws m F genv w d cv cl) (hfn : cl.f = fr.fn)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) fr.blk b isp isr fr.env s)
    (hhd : headInst m fr = some (.call c')) (hce : c'.callee = .external dd)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y')) :
    ∃ (t : CallTarget) (fc : FnFrame),
      y' = (.call t (.fn fc :: st), s) ∧ l = [] ∧ t.code = .decl dd ∧
      fc.fn = fr.fn ∧ fc.blk = fr.blk ∧ fc.pc = fr.pc ∧ fc.env = fr.env ∧
      headInst m fc = some (.call c') ∧
      (haveI : Who := Who.main; (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
        .ret [] (.ok (.inl t), s) := by
  letI : Who := Who.main
  obtain ⟨vb, sc0, pre, rest, stV, hb, -, -, -, -, -, -, -, -, -, hFL, -⟩ := hM
  have hf' : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some (.call c') := by
    simpa [headInst, hf', hb] using hhd
  obtain ⟨hsa, hsr, harg, hmt, htA, hdx⟩ := callSite_F4W hC hD hf' hb hi
  obtain ⟨dc, hdc⟩ := hdx dd hce
  have hcb := Equiv.Whole.RelF4.hcb_of_InF4L_a hL hf'
  have hhide : (c'.tail == .tail || c'.tail == .musttail) = true → s.setMem (s.hideMem true) = s := by
    intro h
    have ht : c'.tail = .tail := by
      cases htk : c'.tail <;> simp_all
    exact Equiv.Whole.CallGlue.hide_of_topFrameEmpty (hFL.2.2.2.2.2.2 cl.fn hH.1 (htA ht)) true
  obtain ⟨r, hr⟩ := (sk_beginCall (sb := 0) (o := o) {} m (declAttrsNilL_F4W hC hD)
    (modFacts_F4W hC hD) cl.fn fr.env c' hsa hsr harg (.inr ⟨dd, hce⟩)).2 o s
  have hRt := rets_beginCall_ext {} m cl.fn fr.env c' hce
  rcases r with e | r
  · have h1 := machineT_of_fnStep (st := st) (fnStep_call_err hf' hb hi hr)
    rw [h1] at hstep
    cases hstep
  obtain ⟨t, rfl, htc⟩ := hRt _ _ _ _ _ hr
  obtain ⟨fc, hfs, hfc1, hfc2, hfc3, hfc4⟩ := fnStep_call_ext hf' hb hi hr htc hdc hcb hhide
  have h1 := machineT_of_fnStep (st := st) hfs
  rw [h1] at hstep
  injection hstep with hl hy
  injection hy with hy
  refine ⟨t, fc, hy.symm, hl.symm, htc, hfc1, hfc2, hfc3, hfc4, ?_, ?_⟩
  · unfold headInst at hhd ⊢; rw [hfc1, hfc2, hfc3]; exact hhd
  · rw [hfc4]; exact hr

/-- **Case 4, the `.external` arm (`ChainStep4Ext4`)** (F6 `chainStep4_ext`): at a related running
frame whose head is a call of an external declaration `d`, the step suspends the frame as `fc` and
leaves the pending call `t` of `.decl d` at the same state. The pending call is `CallF4c`'s `decl` arm
at the link `.decl t s cv.s0 cl.s0 cv.dt fc` (the frame's `MidF4R` moved to `fc`), and the suspended
caller is `CallerAt4`'s `decl` arm at the same position (`μ0 = μ`, `x1 = xc = x`), over the unchanged
stack. -/
theorem chainStep4Ext4 : StartLinkRoomUChain.ChainStep4Ext4 := by
  intro p ws m lm file f args o F genv hS oU _hLib y y' l' _hy hC _hA hk hstep
  obtain ⟨fr, st, c', dd, hy1, hhd, hce⟩ := hk
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨μ, x, lk, hCtx, hFr, hSt⟩ := hC
  have hCW : CorrWith ws (Equiv.Corr.lower p) m := hCtx.1
  have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F4 p hS.1.inF4
  have hL4 := Equiv.Corr.inF4L_of_corrP hD hS.1.inF4 hS.1.sp hS.1.corr
  have hL : Equiv.Corr.bodyL4? false m = true ∧ Equiv.Corr.sigL4a? m = true :=
    ⟨hL4.1, Equiv.Corr.sigL4a?_of_sigL4? hL4.2⟩
  obtain ⟨cv, cl, isp, hLS, hfn, hlen, hMid⟩ := hFr
  have hMid0 := hMid
  obtain ⟨-, d, w, b, isr, hH, -, -, -, hM, -⟩ := hMid0
  obtain ⟨t, fc, hy, -, htc, hfc1, hfc2, hfc3, hfc4, hhd', hbc⟩ :=
    chainStep4F4_ext_core (Equiv.Corr.lower p) ws m F genv oU hCW hD hL hH hfn hM hhd hce hstep
  subst hy
  refine ⟨μ, x, .decl t s cv.s0 cl.s0 cv.dt fc, hCtx, ?_, ?_⟩
  · show StartLinkRoomUChain.CallF4c p ws m F genv oU μ x _ t s
    unfold StartLinkRoomUChain.CallF4c
    rw [htc]
    refine ⟨cv.s0, cl.s0, cv.dt, fc, rfl, cv, cl, isp, c', rfl, rfl, rfl, hfn.trans hfc1.symm,
      hlen.trans hfc3.symm, hhd', hce, hbc, ?_⟩
    rw [hfc2, hfc4]
    exact hMid
  · refine .caller ⟨μ, x, MemMap.Le.refl _, .refl _, rfl, Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩ hSt
    exact ⟨rfl, rfl, fun cv' cl' hv hl hd => Equiv.Whole.ArgvStrEq.linkSeg_congr hv hl hd hLS⟩

end Equiv.Whole.StartLinkRoomUExt
