import Equiv.Whole.StartLinkStepCall
import Equiv.Whole.StartLinkHideFrame
import Equiv.Whole.StartLinkStepCtl
import Equiv.Whole.StartLinkNoStampFnStep
import Equiv.Whole.StartLinkCallBeginCore

/-!
# A3: `fnStep`'s `beginCall` branch under the renaming (`BeginCallArm_stmt`)

The `beginCall` walk is `rrAt_beginCall` (StartLinkCallBeginCore.lean). This file
adds `fnStep`'s continuation after `beginCall` (the tail-call `hideFrame`, the callee's return
attributes and the suspended caller frame) and the reach/static facts of the arm.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkCallBegin
open Equiv.Whole.StartLinkRelCtlArms (SR topNP_env)
open Equiv.Whole.StartLinkStepMem (Hyp oU oL PairEB)
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL)
open Equiv.Whole.StartLinkNoStampProof (InF4B)
open Equiv.Whole.StartLinkCallBeginCore (ActsKeep CodeOf BeginRel CalleeOk rrAt_beginCall)
set_option autoImplicit false

/-! ## `fnStep` at a call instruction -/

section
variable [Who]

/-- What `fnStep` does after `beginCall` (Step.lean:1160-1173). -/
def callK (cfg : SemCfg) (m : Module) (fn : Func) (fr : FnFrame) (cl : Call) :
    (CallTarget ⊕ Val) → M StepRes
  | .inr v => pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }))
  | .inl tgt => do
      let tail := cl.tail == .tail || cl.tail == .musttail
      if tail then hideFrame fn fr.env true
      let cr ← tgt.retAttrs m
      return .inr (.inr (tgt, .fn { fr with k := .inst, tail := tail, site := cl, calleeRet := cr,
                                            callArgs := tgt.args, copyCharge := cl.copyCharge cfg,
                                            calleeLate := CalleeLate.of m tgt.args
                                              cl.retAttrs.noalias tgt.code }))

theorem fnStep_call {cfg : SemCfg} {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {cl : Call}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call cl)) :
    (fnStep cfg m fr : M StepRes) = beginCall cfg m fn fr.env cl >>= callK cfg m fn fr cl := by
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  rfl

omit [Who] in
/-- The callee's return attributes: the same pure read in `m` and in an extension of it. -/
theorem retAttrs_eq {m m' : Module} (hext : StartLinkWf.Ext m m') {cl : Call}
    (hcal : CalleeOk m cl) {code : Code} (hc : CodeOf cl code) :
    ∃ r, (code.retAttrs m : M ParamAttrs) = pure r ∧ (code.retAttrs m' : M ParamAttrs) = pure r := by
  rcases hcal with ⟨g, fn', hg, hf, -⟩ | ⟨d, dc, hd, hdc, -⟩
  · cases code with
    | fn g' =>
      simp only [CodeOf, hg, Callee.defined.injEq] at hc; subst hc
      exact ⟨fn'.retAttrs, by simp [Code.retAttrs, func?_of hf],
        by simp [Code.retAttrs, func?_of (hext.f _ _ hf)]⟩
    | decl d' => simp [CodeOf, hg] at hc
    | block _ _ => exact hc.elim
  · cases code with
    | fn g' => simp [CodeOf, hd] at hc
    | decl d' =>
      simp only [CodeOf, hd, Callee.external.injEq] at hc; subst hc
      exact ⟨dc.retAttrs, by simp [Code.retAttrs, Module.decl?, hdc],
        by simp [Code.retAttrs, Module.decl?, hext.d _ _ hdc]⟩
    | block _ _ => exact hc.elim

omit [Who] in
/-- The linked callee makes the same late claims as the unlinked one: none (F4). -/
theorem calleeLate_link {m lm : Module} (hext : StartLinkWf.Ext m lm) (hm : InF4B m)
    (hde : DeclAttrsNilL m) {cl : Call} (hcal : CalleeOk m cl) {code : Code} (hc : CodeOf cl code)
    (args : List Val) {site : Bool} (hsite : site = false) :
    CalleeLate.of lm args site code = {} := by
  rw [← StartLinkNoStampProof.calleeLate_emptyB hm hde hsite args code]
  rcases hcal with ⟨g, fn', hg, hf, -⟩ | ⟨d, dc, hd, hdc, -⟩
  · cases code with
    | fn g' =>
      simp only [CodeOf, hg, Callee.defined.injEq] at hc; subst hc
      simp only [CalleeLate.of, hf, hext.f _ _ hf]
    | decl d' => simp [CodeOf, hg] at hc
    | block _ _ => exact hc.elim
  · cases code with
    | fn g' => simp [CodeOf, hd] at hc
    | decl d' =>
      simp only [CodeOf, hd, Callee.external.injEq] at hc; subst hc
      simp only [CalleeLate.of, hdc, hext.d _ _ hdc]
    | block _ _ => exact hc.elim

omit [Who] in
theorem renLate_empty (ren : BlockId → BlockId) : renLate ren {} = {} := rfl

variable {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **`fnStep` at a call instruction under the renaming**, from the `beginCall` core. -/
theorem rrAt_fnStep_call {m lm : Module} (hext : StartLinkWf.Ext m lm) (hm : InF4B m)
    (hde : DeclAttrsNilL m) {fr : FnFrame} {fn : Func} {b : Block} {cl : Call}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call cl)) (hcal : CalleeOk m cl)
    (hsite : cl.retAttrs.noalias = false) (hbv : fn.paramAttrs.all (·.byval.isNone) = true)
    {Z : List (BlockId × Nat)} {sU sL : St}
    (hva : ∀ a ∈ sL.acts.getLast?, a.va = none)
    (hcore : RRAt (ActsKeep sL) c k δ startFn oU oL (BeginRel c cl)
      (beginCall {} m fn fr.env cl : M _) (beginCall {} lm fn (fr.env.map (renVal c.ren)) cl)
      Z sU sL) :
    RRAt SInv.top c k δ startFn oU oL (SR c) (fnStep {} m fr : M StepRes)
      (fnStep {} lm (renFnFrame c.ren fr)) Z sU sL := by
  have hfL : lm.funcs[(renFnFrame c.ren fr).fn]? = some fn := hext.f _ _ hf
  rw [fnStep_call hf hb hi, fnStep_call (fr := renFnFrame c.ren fr) hfL hb hi]
  refine StartLinkRelCtlArms.RRAt.bindI (I1 := ActsKeep sL) hcore (fun r r' Z1 t t' hR hs1 hI1 => ?_)
    (fun _ _ _ _ _ => trivial)
  obtain ⟨tgt, tgt', rfl, rfl, hcr, hco⟩ := hR
  obtain ⟨ra, hrU, hrL⟩ := retAttrs_eq hext hcal hco
  have hcode : tgt'.code = tgt.code := hcr.1
  have hrU' : (tgt.retAttrs m : M ParamAttrs) = pure ra := hrU
  have hrL' : (tgt'.retAttrs lm : M ParamAttrs) = pure ra := by
    show (tgt'.code.retAttrs lm : M ParamAttrs) = pure ra
    rw [hcode]; exact hrL
  have hlate := calleeLate_link hext hm hde hcal hco tgt'.args hsite
  have hlateU := StartLinkNoStampProof.calleeLate_emptyB hm hde hsite tgt.args tgt.code
  have hSR : SR c
      (.inr (.inr (tgt, .fn
        { fr with
          k := .inst, tail := (cl.tail == .tail || cl.tail == .musttail),
          site := cl, calleeRet := ra, callArgs := tgt.args, copyCharge := cl.copyCharge {},
          calleeLate := CalleeLate.of m tgt.args cl.retAttrs.noalias tgt.code })))
      (.inr (.inr (tgt', .fn
        { renFnFrame c.ren fr with
          k := .inst, tail := (cl.tail == .tail || cl.tail == .musttail),
          site := cl, calleeRet := ra, callArgs := tgt'.args, copyCharge := cl.copyCharge {},
          calleeLate := CalleeLate.of lm tgt'.args cl.retAttrs.noalias tgt'.code }))) := by
    refine ⟨hcr, ?_⟩
    rw [hcode]; rw [hcr.2.1] at hlate
    simp only [renCallFrame, renFnFrame, hlate, hlateU, hcr.2.1, renLate_empty]
  simp only [callK]
  split
  · refine RRAt.bind (Rv := fun _ _ => True)
      (StartLinkHideFrame.rrAt_hideFrame hbv fr.env _ true hs1 (fun _ => hI1 ▸ hva)) ?_
    intro _ _ Z2 t2 t2' _ hs2 _
    rw [hrU', hrL', pure_bind, pure_bind]
    exact RRAt.pure hSR hs2 trivial
  · rw [hrU', hrL', pure_bind, pure_bind]
    exact RRAt.pure hSR hs1 trivial

end

/-! ## Static facts at the call instruction -/

/-- **The callee of an F4 call of class `.call` in a well-formed module** is a definition or a
declaration of `m` at the call's own type (`Call.shapeOk_facts`; `callL4` excludes `.indirect`,
`instCls` excludes `.intrinsic`). -/
theorem calleeOk_of {m : Module} (hwf : m.wf = .ok ()) {g : FnId} {fn : Func} {l : Label}
    {b : Block} (hf : m.funcs[g]? = some fn) (hb : fn.blocks[l]? = some b) {pc : Nat} {cl : Call}
    (hi : b.insts[pc]? = some (.call cl)) {ha : Bool} (hl4 : Equiv.Corr.callL4 ha cl = true)
    (hcls : instCls (.call cl) = .call) : CalleeOk m cl := by
  have hsh := inst_shape_ok hwf hf hb hi
  simp only [Inst.shapeOk, Check.bind_eq_ok] at hsh
  have hfx := Call.shapeOk_facts hsh.1
  cases hc : cl.callee with
  | defined g' =>
    rw [hc] at hfx
    obtain ⟨fn', h1, h2⟩ := hfx.2
    exact Or.inl ⟨g', fn', hc, h1, h2⟩
  | external d =>
    rw [hc] at hfx
    obtain ⟨dc, h1, h2⟩ := hfx.2
    exact Or.inr ⟨d, dc, hc, h1, h2⟩
  | intrinsic i => simp [instCls, hc] at hcls
  | indirect q => simp [Equiv.Corr.callL4, hc] at hl4

/-! ## The arm -/

/-- **A3 (`BeginCallArm_stmt`)**, from the linked start activation's `va = none` at every reached
linked configuration (`StartLinkHideFrame.StartActNoVa_stmt`; it is used only by
the tail-call `hideFrame`). The `beginCall` walk is `rrAt_beginCall`. -/
theorem beginCallArm_of (hNV : StartLinkHideFrame.StartActNoVa_stmt) :
    StartLinkStepCall.BeginCallArm_stmt := by
  intro p m lm file f args o h hAc δ Z sf xU xL fr st fn b cl hP _hIn hx hfn hb hi hl4 hcls _hO
    hRel
  letI : Who := Who.main
  have hC : UBFreeOracleIndepAReach.InSetting m f args o :=
    StartLinkByteReadReach.inSetting_of_hyp h hAc
  have hm : Equiv.Corr.InF4L m :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p h.inF4) h.inF4 h.sp h.corr
  have hmB : InF4B m := StartLinkNoStampProof.inF4B_of h.inF4 h.corr
  have hde : DeclAttrsNilL m := StartLinkNoStampProof.declAttrsNilL_of h.inF4 h.corr
  have hwf : m.wf = .ok () := UBFreeOracleIndepAFnStepRet.wf_of_setting hC
  have hext : StartLinkWf.Ext m lm := StartLinkRel.ext_of_F4 h.inF4 h.corr h.link
  have hl4' : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) cl = true := hl4
  have hnp := topNP_env (StartLinkByteReadReach.topNPReachU h hAc) hP.1.1 hx
  have hcg : (Cut.ofLink m lm).g = m.globals.size := rfl
  have hG : ∀ a ∈ cl.args, opdG (Cut.ofLink m lm).g a.val = true := by
    intro a ha
    rw [hcg]
    refine StartLinkStepCtl.opdG_inst hwf hfn hb hi a.val ?_
    simp only [Inst.opdTys, Call.opdTys, List.map_append, List.map_map, List.mem_append]
    exact Or.inr (List.mem_map.2 ⟨a, ha, rfl⟩)
  have hcal : CalleeOk m cl := calleeOk_of hwf hfn hb hi hl4' hcls
  have hsite : cl.retAttrs.noalias = false := by
    rw [(UBFreeOracleIndepAStack.site_of_callL4 hl4').2.1]
  have hbv : fn.paramAttrs.all (·.byval.isNone) = true :=
    (UBFreeOracleIndepAFnStep.attrs_of hm (Array.mem_of_getElem? hfn)).2.2
  have hva : ∀ a ∈ xL.2.acts.getLast?, a.va = none :=
    hNV p m lm file f args o
      ⟨h.inF4, h.sp, h.corr, h.run, h.fileOk, h.gep, h.refusal, h.link, h.start, h.lib⟩
      xL hP.1.2
  exact rrAt_fnStep_call hext hmB hde hfn hb hi hcal hsite hbv hva
    (rrAt_beginCall hext hm hde fn hnp hl4' hcal hG hRel.st)

end Equiv.Whole.StartLinkCallBegin
