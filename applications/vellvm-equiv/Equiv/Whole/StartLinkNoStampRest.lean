import Equiv.Whole.StartLinkNoStampFnStep

/-! # startlink (c4): `noStamp_reach4_stmt`, the other five cases and the theorem

It proves `StartCase`, `InitCase`, `EnvStepCase`,
`FnResumeCase` and `EnvResumeCase` as stated in `StartLinkNoStampProof` (no restatement), and with
`StartLinkNoStampFnStep.fnStepCase` gives `noStamp_reach4 : StartLinkNoStamp.noStamp_reach4_stmt`.

* The stack shape (`UBFreeOracleIndepAStack.stackOkL_of_reach`) is re-proved over `NSSetting`
  (`stackOkL_of_reachNS`): the original reads `InSetting`, of which only `InF4L` and the
  declarations' facts are used, and `InF4B` gives those.
-/

namespace Equiv.Whole.StartLinkNoStampProof

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB
open Equiv.Whole.UBFreeOracleIndepAReach (machineT_inl run_map_ok)
open Equiv.Whole.UBFreeOracleIndepAReachResume (mfix_checkAttrsAll)
open Equiv.Whole.UBFreeOracleIndepAEnvAvoid (rets_checkAttrsAll_av size_hideMem)
open Equiv.Whole.UBFreeOracleIndepAStack (StackOkL SuspF4 StepOk rets_func? rets_block? rets_leave
  site_of_callL4 copyCharge_zero rets_envStep rets_fnResume rets_envResume)

set_option autoImplicit false

/-! ## The stack shape over `NSSetting` -/

section
variable [Who]

omit [Who] in
theorem rets_retAttrsB {m : Module} (hm : InF4B m) (hde : DeclAttrsNilL m)
    (t : CallTarget) : Rets (fun r => r = {}) (t.retAttrs m : M ParamAttrs) := by
  unfold CallTarget.retAttrs Code.retAttrs
  split
  · exact Rets.bind_of (rets_func? m _) fun _ hfn => Rets.pure (hm.attrs hfn).2.1
  · unfold Module.decl?
    split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      simp only [pure_bind]
      exact Rets.pure this.2
    · exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
  · exact Rets.pure rfl

/-- `UBFreeOracleIndepAStack.rets_fnStep` over `InF4B`. -/
theorem rets_fnStepB (cfg : SemCfg) {m : Module} (hm : InF4B m) (hde : DeclAttrsNilL m)
    (fr : FnFrame) : Rets StepOk (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  refine Rets.bind_of (rets_func? m fr.fn) fun fn hfn => ?_
  refine Rets.bind_of (rets_block? fn fr.blk) fun b hb => ?_
  obtain ⟨hins, hterm⟩ := hm.blockL4 hfn hb
  dsimp only
  split
  · rename_i c hc
    have hcin : Inst.call c ∈ b.insts := List.mem_of_getElem? hc
    have hcall : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true := by
      have := List.all_eq_true.mp hins _ hcin
      simpa [Equiv.Corr.instL4] using this
    obtain ⟨hsa, hsr, hmd, harg⟩ := site_of_callL4 hcall
    refine Rets.bind fun r => ?_
    split
    · exact Rets.pure trivial
    · rename_i tgt
      split
      all_goals
        first
        | (refine Rets.bind_of (rets_retAttrsB hm hde tgt) fun cr hcr => Rets.pure ?_)
        | (refine Rets.bind fun _ => Rets.bind_of (rets_retAttrsB hm hde tgt) fun cr hcr =>
            Rets.pure ?_)
        exact ⟨(by intro _ _ h; cases h), hsa, hsr, hmd, harg, copyCharge_zero cfg harg, hcr,
          calleeLate_emptyB hm hde (by rw [hsr]) _ _⟩
  · inl_walk
  · inl_walk
  · split
    next => inl_walk
    next => inl_walk
    next => inl_walk
    next =>
      exact UBFreeOracleIndepAStack.rets_mono (rets_leave fn _ _) fun y hy => by
        subst hy; intro e h; cases h
    next o ht =>
      refine Rets.bind fun v => ?_
      refine Rets.bind fun w => ?_
      exact UBFreeOracleIndepAStack.rets_mono (rets_leave fn _ _) fun y hy => by
        subst hy; intro e h; cases h
    next => exact Rets.throw _
    all_goals
      rename_i ht
      rw [ht] at hterm
      simp [Equiv.Corr.termL4] at hterm

end

/-- **`StackOkL` along `ReachL`** over `NSSetting` (`UBFreeOracleIndepAStack.stackOkL_of_reach`). -/
theorem stackOkL_of_reachNS {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : NSSetting m f args) {x : MCfg} (hx : ReachL m f args o x) : StackOkL x.1 := by
  obtain ⟨p, file, hp, hc, -⟩ := hC
  have hm := inF4B_of hp hc
  have hde := declAttrsNilL_of hp hc
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp)
  induction hx with
  | start h => simp [StackOkL, rootStack, SuspF4]
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have h := machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, -, he⟩ := run_map_ok h
      cases he
      exact ih
    | .exec (.fn fr) st, h =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepOk y := rets_fnStepB {} hm hde fr _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ⟨ih, hy⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .exec (.env e) st, h =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepOk y := rets_envStep {} hdb e _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ⟨ih, hy⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (susp :: st), h =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨y, h1, he⟩ := run_map_ok h
      cases r with
      | unwind e => exact absurd rfl (ih2 e)
      | ret v =>
        have hy : ∃ c, y = .inl c := by
          cases susp with
          | fn fr => exact rets_fnResume m fr v _ _ _ _ _ h1
          | env e => exact rets_envResume e v _ _ _ _ _ h1
        obtain ⟨c, rfl⟩ := hy
        cases he
        exact fun c hc => ih1 c (List.mem_cons_of_mem _ hc)

/-! ## The two resume cases -/

/-- **`EnvResumeCase`** (proved): the entry function's result moves into the start frame's `exit`
(it avoids `[]` by `RetAvoid`); the other arms keep the frame or return the unwind as it is.
`EnvFrame.resume` keeps "no handler" (`envResume_noHandlers`). -/
theorem envResumeCase : EnvResumeCase := by
  intro m f args o _ r e st s _ hI l y s' hrun x' hk
  have hH : s'.atexit.handlers = [] :=
    UBFreeOracleIndepAEnvFacts.Preserves.ok (envResume_noHandlers e r) hI.2 hrun
  refine ⟨?_, hH⟩
  obtain ⟨hR, hS⟩ := hI.1
  have hE : CFNS (.env e) := hS _ List.mem_cons_self
  have hst : ∀ fr' ∈ st, CFNS fr' := fun fr' h => hS _ (List.mem_cons_of_mem _ h)
  cases r with
  | ret v =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_modify] at h1; cases h1
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.retK, Sum.inl.injEq] at hk; subst hk
      refine ⟨⟨hE.1, fun w hw => ?_⟩, hst⟩
      simp at hw; subst hw; exact hR
    · rw [SemM.run_pure] at hrun; cases hrun
      simp only [FVM.retK, Sum.inl.injEq] at hk; subst hk
      exact ⟨hE, hst⟩
    · simp only [wholeMem_mem] at hrun
      obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_get] at h1; cases h1
      obtain ⟨l1, a, s2, l3, h1, h3⟩ := run_bind_ok_inv h2
      obtain ⟨_, _, _, _, h1, h4⟩ := run_bind_ok_inv h3
      obtain ⟨_, _, _, _, h1, h5⟩ := run_bind_ok_inv h4
      obtain ⟨_, _, s3, _, h1, h6⟩ := run_bind_ok_inv h5
      rw [SemM.run_pure] at h6; cases h6
      simp only [FVM.retK, Sum.inl.injEq] at hk; subst hk
      exact ⟨hE, hst⟩
  | unwind _ =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨_, _, _, _, _, h2⟩ := run_bind_ok_inv hrun
      rw [SemM.run_throw] at h2; cases h2
    · simp only [unsupported, SemM.run_throw] at hrun; cases hrun

/-- **`FnResumeCase`** (proved): the caller is `FrameF4` and the result no unwind
(`stackOkL_of_reachNS`), so `fnResume` pushes the checked result (`rets_checkAttrsAll_av`) into a
frame with no pending arguments and no late claims. `fnResume` fixes the exit state
(`keeps_fnResume`). -/
theorem fnResumeCase : FnResumeCase := by
  intro m f0 args0 o hS r fr st s hR h l y s' hr x' hx
  letI : Who := Who.main
  have hH : s'.atexit.handlers = [] :=
    UBFreeOracleIndepAEnvFacts.Preserves.ok
      (preserves_of_fixes (keeps_fnResume m fr r) (fun a => a.handlers = [])) h.2 hr
  refine ⟨?_, hH⟩
  have hok := stackOkL_of_reachNS hS hR
  have hF : FrameF4 fr := hok.1 _ List.mem_cons_self
  have hnu := hok.2
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hF
  obtain ⟨p, file, hp, hc, -⟩ := hS
  have hm := inF4B_of hp hc
  obtain ⟨hRv, hS'⟩ := h.1
  have hfr : FnNS fr := hS' _ List.mem_cons_self
  have hst : ∀ fr' ∈ st, CFNS fr' := fun fr' h => hS' _ (List.mem_cons_of_mem _ h)
  have hk' : fr.k = .inst := by
    cases e : fr.k with
    | inst => rfl
    | invoke n u => exact absurd e (hk n u)
  unfold fnResume at hr
  rw [hcc, releaseCopies_zero, pure_bind] at hr
  cases hf : m.funcs[fr.fn]? with
  | none =>
    simp only [Module.func?, hf] at hr
    obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
    cases h1
  | some fn =>
    rw [func?_of hf, pure_bind] at hr
    cases r with
    | unwind e => exact absurd rfl (hnu e)
    | ret v =>
      dsimp only at hr
      rw [hcr, hcl, UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg, hk'] at hr
      have key : ∀ {s0 : St} {l0 : List Event} {w : Val} {s1 : St},
          (checkAttrsAll "call result" [{}, {}] {} v : M Val).run o s0 = .ret l0 (.ok w, s1) →
          retK st (Sum.inl (CallFrame.fn
            { «fn» := fr.fn, blk := fr.blk, pc := fr.pc + 1, env := Array.push fr.env w })) =
            Sum.inl x' → MNS x' := by
        intro s0 l0 w s1 h1 hx0
        have hw : VAvoid [] w := rets_checkAttrsAll_av [] v o s0 l0 w s1 h1 hRv
        simp only [FVM.retK, Sum.inl.injEq] at hx0
        subst hx0
        exact ⟨⟨env_push hfr.1 hw, fun v hv => by simp at hv, rfl⟩, hst⟩
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
        obtain ⟨l3, w, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
        simp only [SemM.run_pure] at h4; cases h4
        exact key h3 hx
      · obtain ⟨l3, w, s3, l4, h3, h4⟩ := run_bind_ok_inv hr
        simp only [SemM.run_pure] at h4; cases h4
        exact key h3 hx

open LLVM2Lean.IR.CallKept (KT)
open Equiv.Whole.UBFreeOracleIndepB (kt_true)

/-- `argv`'s set-up returns a pointer to its array block. -/
theorem kt_argvSetupL_ns [Who] (file : String) :
    KT (fun _ => True) (Equiv.Sim.L.argvSetupL file : M Val) (fun v _ => VAvoid [] v) := by
  unfold Equiv.Sim.L.argvSetupL
  refine (kt_true _).bind fun _ => (kt_true _).bind fun _ => (kt_true _).bind fun _ =>
    (kt_true _).bind fun _ => (kt_true _).bind fun arr => (kt_true _).bind fun _ =>
      KT.pure _ fun _ _ => .ptr _ (PAvoid.val (by simp))

/-- `main`'s arguments avoid `[]`: `argc`, the `argv` array pointer, or zeros and null. -/
theorem kt_mainArgsL_ns [Who] {file : String} {fn : Func} {args : M (List Val)}
    (h : Equiv.Whole.mainArgsL file fn = .ok args) :
    KT (fun _ => True) args (fun vs _ => ∀ v ∈ vs, VAvoid [] v) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · cases h
    refine (kt_argvSetupL_ns file).bind fun v => KT.pure _ fun s hv w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .int _ _
    · exact hv
  · revert h
    generalize hr : (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs =>
      intro h; cases h
      refine KT.pure _ fun s _ w hw => ?_
      refine UBFreeOracleIndepB.mapM_except_forall (fun t b h => ?_) _ _ hr w hw
      split at h
      · cases h; exact .int _ _
      · cases h; exact .int _ _
      · cases h; exact .ptr _ (PAvoid.val (by simp))
      · cases h

/-- **`StartCase`** (proved): `main`'s arguments avoid `[]` (`kt_mainArgsL_ns`), the start frame
holds no value, and the set-up keeps the initial exit state (`setup_code`), which has no
handler. -/
theorem startCase : StartCase := by
  intro m f args o hS l c s h
  obtain ⟨p, file, hp, hc, hs⟩ := hS
  obtain ⟨fn, -, -, ha⟩ := UBFreeOracleIndepB.startL_inv hs
  have hk : KT (fun _ => True) (Equiv.Whole.mainSetupG m f args)
      (fun t _ => ∀ v ∈ t.args, VAvoid [] v) := by
    unfold Equiv.Whole.mainSetupG
    exact (kt_true _).bind fun _ =>
      (@kt_mainArgsL_ns Who.main _ _ _ ha).bind fun vs => KT.pure _ fun _ h => h
  have h1 := hk.run (o := o) (s := St.init) trivial
  have h2 := (UBFreeOracleIndepB.setup_code m f ha).run (o := o) (s := St.init) rfl
  rw [h] at h1 h2
  refine ⟨⟨h1, fun fr hfr => ?_⟩, ?_⟩
  · simp only [rootStack, List.mem_singleton] at hfr
    subst hfr
    exact ⟨fun v hv => by simp [EnvFrame.start] at hv, fun v hv => by simp [EnvFrame.start] at hv⟩
  · rw [h2.2]; rfl

/-! ## The init case -/

open Equiv.Whole.UBFreeOracleIndepAEnvAvoid (initFn_av)

section
variable [Who]

/-- A finished `initFn`'s frame has no late claims (the record's default). -/
theorem initFn_late (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs)
    {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (initFn cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    fr.calleeLate = {} := by
  unfold initFn at h
  obtain ⟨l0, fn, s0, l0', h0, h⟩ := run_bind_ok_inv h
  split at h
  · obtain ⟨l1, args1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    obtain ⟨l3, u3, s3, l4, h3, h⟩ := run_bind_ok_inv h
    obtain ⟨l5, u5, s5, l6, h5, h⟩ := run_bind_ok_inv h
    obtain ⟨l7, args2, s7, l8, h7, h⟩ := run_bind_ok_inv h
    obtain ⟨l9, u9, s9, l10, h9, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  · obtain ⟨l1, u1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    have : (throwIllFormed "call: argument count" : M Unit).run o s0 =
        .ret [] (.error (.illFormed "call: argument count"), s0) := rfl
    rw [this] at h1; cases h1

end

/-- **`InitCase`** (proved): a defined callee's frame binds the call's arguments (`initFn_av` at
`A = []`) and has no pending arguments and no late claims; a declaration's frame holds the call's
arguments and no result. `init` fixes the exit state (`keeps_init`). -/
theorem initCase : InitCase := by
  intro m f0 args0 o hS c st s _ h l fr s' hr
  letI : Who := Who.main
  have hH : s'.atexit.handlers = [] :=
    UBFreeOracleIndepAEnvFacts.Preserves.ok
      (preserves_of_fixes (keeps_init {} m c) (fun a => a.handlers = [])) h.2 hr
  refine ⟨?_, hH⟩
  obtain ⟨p, file, hp, hc, -⟩ := hS
  have hm := inF4B_of hp hc
  obtain ⟨hca, hst⟩ := h.1
  obtain ⟨code, args, argTys, site⟩ := c
  cases code with
  | fn f =>
    unfold IR.init at hr
    dsimp only at hr
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf] at hr
      obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
      cases h1
    | some fn =>
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      simp only [func?_of hf, pure_bind, hm.2 fn hfn, Bool.false_eq_true, ite_false] at hr
      have key : ∀ {o' : Orc} {s0 : St} {l0 : List Event},
          (do let __do_lift ← initFn {} m f args site; pure (CallFrame.fn __do_lift) :
            M CallFrame).run o' s0 = .ret l0 (.ok fr, s') → MNS (MState.exec fr st) := by
        intro o' s0 l0 hr0
        obtain ⟨l1, fr0, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        obtain ⟨-, rfl, rfl⟩ := h2
        obtain ⟨-, -, henv, hca0⟩ := initFn_av [] {} m f fn site hf (hm.paramAttrs hfn) h1
        refine ⟨⟨fun w hw => ?_, by simp [hca0], initFn_late {} m f args site h1⟩, hst⟩
        obtain ⟨k, hk⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hw)
        obtain ⟨v, hv, hvw⟩ := henv k w hk
        exact hvw (hca v (List.mem_of_getElem? hv))
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
        cases h1
      · exact key hr
  | decl d =>
    unfold IR.init at hr
    dsimp only at hr
    obtain ⟨l1, dc, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
    obtain ⟨-, rfl, rfl⟩ := h2
    exact ⟨⟨hca, fun v hv => by simp at hv⟩, hst⟩
  | block _ _ =>
    unfold IR.init at hr
    cases hr

/-! ## The environment step -/

open Equiv.Whole.UBFreeOracleIndepAEnvCase (mk_prelude mk_acc_actMark rets_beginExit)
open Equiv.Whole.UBFreeOracleIndepAEnvAvoid (exec_av)

/-- **`EnvStepCase`** (proved): exit processing with no handler returns the result the frame
held; a started frame, `.hang`, `.next` and `exit`'s `beginExit` keep the frame's arguments and
hold no new result; a built-in's `.ret v` is `malloc`'s pointer (`.val`), `free`'s `void` or an
output call's `int` (`exec_av` at `A = []`). The step keeps "no handler" over F4's library heads
(`envStep_noHandlersLib`). -/
theorem envStepCase : EnvStepCase := by
  intro m f args o hC e st s hx hI l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨p, file, hp4, hc, -⟩ := hC
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  have hH : s'.atexit.handlers = [] :=
    UBFreeOracleIndepAEnvFacts.Preserves.ok (UBFreeVCNoHandlers.envStep_noHandlersLib {} hdb e)
      hI.2 hrun
  refine ⟨?_, hH⟩
  obtain ⟨⟨hcur, hS⟩, hh⟩ := hI
  replace hh : s.atexit.handlers = [] := hh
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE] at hrun
    unfold exitStep at hrun
    obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hrun
    rw [run_get] at h1; cases h1
    simp only [hh] at h2
    cases how with
    | main =>
      simp only [throwIllFormed] at h2
      exact absurd (show (throw _ : M StepRes).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | status c => simp only at h2; exact absurd h2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact ⟨hcur.2 v hex, hS⟩
  | none =>
    have hat := declAttrsNilL_of hp4 hc
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp only [envStep, hex, Module.decl?, hd] at hrun
      obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv hrun
      exact absurd (show (throw _ : M Decl).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
    | some dc =>
      obtain ⟨fn, hbi, hf⟩ := hdb _ _ hd
      have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
      have hpa := (hat dc hmem).1
      have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
      simp only [envStep, hex, Module.decl?, hd, hbi, hr, pure_bind] at hrun
      cases hst : e.started with
      | true =>
        simp only [hst, ↓reduceIte] at hrun
        rw [SemM.run_pure] at hrun; cases hrun
        simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
        exact ⟨hcur, hS⟩
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨_, as, s1, _, h1, hrun⟩ := run_bind_ok_inv hrun
        obtain ⟨_, s0, s2, _, hg, hrun⟩ := run_bind_ok_inv hrun
        rw [run_get] at hg; cases hg
        obtain ⟨_, r, s5, _, hw, hrun⟩ := run_bind_ok_inv hrun
        unfold withLimits at hw
        obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
        rw [run_modify] at hm; cases hm
        obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
        rw [SemM.run_pure] at hw; cases hw
        have hV := exec_av (A := []) hf e dc as (by simp) rfl (by simp) hxr
        cases r with
        | ret v =>
          simp only at hrun
          obtain ⟨_, v1, s7, _, hbr, hr2⟩ := run_bind_ok_inv hrun
          have hv1 : v1 = v := by
            unfold builtinResult at hbr
            rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hpa] at hbr
            split at hbr
            · obtain ⟨_, _, _, _, hu, _⟩ := run_bind_ok_inv hbr
              exact absurd (show (throw _ : M Unit).run o s5 = _ from hu)
                (by rw [SemM.run_throw]; simp)
            · simp only [pure_bind, SemM.run_pure] at hbr; cases hbr; rfl
          subst hv1
          obtain ⟨_, _, s8, _, hpe, hr3⟩ := run_bind_ok_inv hr2
          rw [SemM.run_pure] at hr3; cases hr3
          simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
          exact ⟨hV v1 rfl, hS⟩
        | exit c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hr2⟩ := run_bind_ok_inv hrun
          have hy := rets_beginExit e (.status c) _ _ _ _ _ hr2
          subst hy
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact ⟨⟨hcur.1, fun v hv => absurd hv (by simp)⟩, hS⟩
        | trap =>
          exfalso
          simp only at hrun
          obtain ⟨_, _, s8, _, -, hr2⟩ := run_bind_ok_inv hrun
          exact absurd (show (throw _ : M StepRes).run o s8 = _ from hr2)
            (by rw [SemM.run_throw]; simp)
        | hang =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact ⟨⟨hcur.1, fun v hv => absurd hv (by simp)⟩, hS⟩
        | next c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact ⟨⟨hcur.1, fun v hv => absurd hv (by simp)⟩, hS⟩

/-! ## The theorem -/

/-- **`noStamp_reach4_stmt`** (proved): in F4, no
reached configuration holds a stamped pointer. -/
theorem noStamp_reach4 : StartLinkNoStamp.noStamp_reach4_stmt :=
  noStamp_reach4_of_cases startCase initCase fnStepCase envStepCase fnResumeCase envResumeCase

end Equiv.Whole.StartLinkNoStampProof
