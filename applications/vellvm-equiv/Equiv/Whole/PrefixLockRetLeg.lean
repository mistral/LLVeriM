import Equiv.Whole.PrefixLockL4
import Equiv.Whole.PrefixLockRetStepX

/-!
# Layer 4: the return leg at `Lk` (R)

This file proves `PrefixLockL4.leg_ret_stmt` from one named premise, `RetResumeN5`. The premise
is about Vellvm only.

The proof, at a real return `x ⟶ x'` with the lock at `z` (`SimPos F x z`):

* The lock's segment is at the same `ret` (`SimPos`: same frame and state). `ret_step4X_gen`
  (`PrefixLockRetStepX`, at `Ss := (· = ·)` and `R := ⊥`) gives `StepF3G`'s alternative 1 at
  `y = z` or alternative 2 (UB). Alternatives 3 and 4 need `R`, and alternative 5 needs a
  `Bad` position with an empty code (`not_bad_nil`).
* UB: LLVM2Lean's segment ends in UB, so its run of `main` is UB (`DoneL`), as in the jump leg.
* Return: the head cell of `ResumeOK` gives the call's `CallSimX`. It is applied at `y = z` with
  `logKX` from alternative 1 and gives `x2` (one `VStep4` from `z`, a `ret` that pops the lock's
  head caller `c'`) with `R_F4X` on the caller's resumed segment.
* Fact 2: the callee's rest ends in `ok (ret w)`, so `restL … >>= resumeK …` is the caller's
  resumed segment (`restL_ret_resumeK`, inlined here as `restL_ret_resume`).
* Fact 4: the tail of `ResumeOK`, moved to `x2` by `ResumeOK.mono`.
* `x2 = retLockNext z x'`: same frame (`CallerSim`), same callers and log; the state is the
  caller's continuation run from the same return state. The lock's continuation is `c'.kV`, the
  real one `c.kV`. Their two runs end in the same state by `RetResumeN5`.

`RetResumeN5` is a named premise: at a reachable return, the real
and the lock's caller continuations end in the same state. Its conclusion is a state equality of
two `RunsTo` runs, so a printing callee does not affect it. It is true only with the call site
pinned in `CallerSim`; every producer of `CallerSim` (the call leg, `ResumeOK`'s
`CallSimX`) supplies it. The discharge is **not** the TauTo `callerSim_ret_runsTo` (its `hy`
is false for printing callees). It goes through, all in `PrefixLockRetSpec`:
1. `frame_callSpec` in `OutTo` form (`CallSpecOut`), with the nested-call side conditions
   (`CallSide`, discharged on `Reach4` by `callSide_reach4`);
2. the `OutTo` twins `vstep_call_kV_runsTo_out` / `callerSim_ret_runsTo_out`;
3. a frame decomposition: from `Reach4 p F x` and `x.callers = c :: cs`, the `VStep.call` that
   pushed `c`, then `FrameSteps … (c :: cs)` up to `x`;
4. call-data identification: the pinned `CallerSim`'s call data is the pushing step's
   (`ghost_on_walk_of_prem`, `call_unique`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockRetLeg

open Equiv.Bridge (MemMap ValRel)
open Equiv.Corr (CorrWith FnWit InF4D)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VCaller VStep RunsTo LogExt Bad headAccess)
open Equiv.Whole.GlueF4 (Reach4 VStep4 VSteps4 VSteps4.single LibCallStep)
open Equiv.Whole.GlueF1 (SegV SegL contL restL)
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X DoneL SimPos CallerSim CallersSim RetStep)
open Equiv.Whole.UBFreePrefixLockCallRet (retLockNext)
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK CallSimX resumeK KL LegCtx leg_ret_stmt)
open LLVM2Lean.IR (Module St Ret CallTarget M Event Outcome Label Env)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **N5, at a reachable return** (named premise): if callers `c` (real) and `c'` (the lock's) are
`CallerSim`, the callee returned `v` in `s2` with frame `fm`, and both continuations run from the
return state, they end in the same state. This is `callerSim_ret_runsTo`'s conclusion. Its `hy`
(the callee's `CallSpec`) comes from the (b) lemma at the call site that `CallerSim` pins. -/
def RetResumeN5 (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ (x : VPos) (c c' : VCaller) (cs : List VCaller) (v : dvalue) (s2 s3 s3' : FusedS) (fm : Frame),
    Reach4 p F x → x.callers = c :: cs → x.top.code = [] →
    RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 →
    s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
    CallerSim F c c' →
    RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 →
    RunsTo F (c'.kV (.inr v)) (retSt c.st s2 fm) () s3' → s3 = s3'

/-- No run hypothesis fails at an empty code (every `Bad` reads the head instruction). -/
theorem not_bad_nil {F : FTab} {x : VPos} (hc : x.top.code = []) : ¬ Bad F x := by
  have hh : headAccess x = none := by simp [headAccess, hc]
  rintro ((⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩) | hb |
    ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩)
  · rw [hh] at h; cases h
  · rw [hh] at h; cases h
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := Equiv.Whole.RunHypF3.badInbounds_head hb
    rw [hc] at h; cases h
  · rw [hh] at h; cases h
  · rw [hc] at h; cases h

/-- A `VStep4` that pops the head caller `c'` is a `VStep.ret` to `c'`'s frame. -/
theorem vstep4_pop {q : mcfg dtyp} {F : FTab} {z x2 : VPos} {c' : VCaller} {cs' : List VCaller}
    (h : VStep4 q F z x2) (hz : z.callers = c' :: cs') (hx : x2.callers = cs') :
    ∃ (v : dvalue) (s2 s3 : FusedS) (fm : Frame),
      RunsTo F (denote_terminator z.top.term) z.st (.inr v) s2 ∧
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c'.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      RunsTo F (c'.kV (.inr v)) (retSt c'.st s2 fm) () s3 ∧
      x2 = ⟨c'.frm, cs', s3, z.log⟩ := by
  rcases h.1 with ⟨hv, -⟩ | hl
  · cases hv with
    | instr fr i c cs s s' log log' _ _ _ _ =>
      simp only at hz hx; subst hx; exact absurd hz.symm (List.cons_ne_self _ _)
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 _ _ _ _ _ _ _ =>
      simp only at hz hx; subst hz
      have := congrArg List.length hx; simp at this; omega
    | jump fr cs s s' s'' log tgt b _ _ _ _ =>
      simp only at hz hx; subst hx; exact absurd hz.symm (List.cons_ne_self _ _)
    | ret fr c cs s s2 s3 log v fm _ ht hfm hk =>
      simp only [List.cons.injEq] at hz hx
      obtain ⟨rfl, rfl⟩ := hz
      exact ⟨v, s2, s3, fm, ht, hfm, hk, rfl⟩
  · have hc := Equiv.Whole.UBFreeF4Converse4.libCallStep_callers hl.1
    rw [hz, hx] at hc; exact absurd hc.symm (List.cons_ne_self _ _)

/-- **Fact 2 at the callee's return** (`restL_ret_resumeK`, inlined): if the callee's rest
ends in `ok w` after events `l`, the callee's rest under `resumeK` is `l` then the caller's resumed
segment under `K`. -/
theorem restL_ret_resume (m : Module) (o : Orc) {cle : SegL} (cl : SegL)
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    {l : List Event} {w : Ret} {s2 : St} (h : restL m o cle = .ret l (.ok w, s2)) (n : Nat)
    (K : KL) :
    restL m o cle >>= resumeK m o cl kL K =
      FVM.T.prepend l (restL m o { cl with run := fun X => kL X w s2, fuel := n } >>= K) := by
  rw [h, FVM.T.ret_bind]; rfl

/-- **The return leg at `Lk`** (R), from `RetResumeN5` at reachable returns of programs in the setting. -/
theorem leg_ret (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F, RetResumeN5 p F) :
    leg_ret_stmt := by
  intro p m file ws o f args hctx F genv x x' z hx hz hsim hR _
  have hC : CorrWith ws (Equiv.Corr.lower p) m := hctx.2.2.1
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hctx.1.1
  obtain ⟨μ, cv, cl, evs, K, hRX, hK0, hrun, hRes⟩ := hz
  obtain ⟨htop, hst, hlog, hcs⟩ := hsim
  -- the real return
  obtain ⟨hv, hcode, cx, hcx⟩ := hR
  have hxR := hx
  obtain ⟨xt, xcs, xs, xl⟩ := x
  cases hv with
  | instr fr i c cs s s' log log' hc _ _ _ => simp only at hcode; rw [hc] at hcode; cases hcode
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc _ _ _ _ _ _ =>
    simp only at hcode; rw [hc] at hcode; cases hcode
  | jump fr cs s s' s'' log tgt b _ _ _ _ => simp at hcx
  | ret fr c cs s s2 s3 log v fm _ ht hfm hk =>
  simp only at htop hst hlog hcs hcode
  subst htop hst hlog
  -- the lock's head caller
  obtain ⟨c', cs', hzc, hcc', hcs'⟩ : ∃ c' cs', z.callers = c' :: cs' ∧ CallerSim F c c' ∧
      CallersSim F cs cs' := by
    match hzc : z.callers, hcs with
    | c' :: cs', hcs => exact ⟨c', cs', rfl, hcs⟩
    | [], hcs => exact hcs.elim
  -- the lock's segment at the `ret`
  have hzt : z.top.code = [] := hcode
  rcases Equiv.Whole.PrefixLockRetStepX.ret_step4X_gen (Equiv.Corr.lower p) ws m F genv o hC hD
      (Ss := fun a b => a = b) (R := fun _ _ _ _ => False) hRX hzt ht rfl with
    ⟨v1, w, st', s', μ', -, hRF, hst2, hcl, hFB, hle, hvr, hMF, hSK, hFK, hkeep, hAF, y, rfl, -, -,
      hyruns, -, hLM, hSL, hAI, hlogK⟩ |
    ⟨msg, msg', s', -, hub⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hF⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      x1, rfl, hlen, -⟩ |
    ⟨y, rfl, -, hbad⟩
  rotate_left
  · -- UB in the terminator: LLVM2Lean's run of `main` is UB
    refine .inl ⟨evs, msg', s', ?_⟩
    rw [hrun]
    unfold restL
    rw [hub]
    simp [contL, hK0]
  · exact hF.elim
  · exact absurd hlen (by omega)
  · exact absurd hbad (not_bad_nil hzt)
  -- the return
  obtain ⟨hv1, hst'⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det ht hyruns
  cases hv1; subst hst'
  obtain ⟨fm0, hfm0⟩ := hRF.1
  -- the head cell of `ResumeOK`
  rw [hzc] at hRes
  obtain ⟨μc, μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, K', h1, hx1z, hcx1, hlx, hsv0, hdt0, hsl0,
    hμc, hxcx1, hlxc, hxcs, hCS, hK, hK'0, hRes'⟩ := hRes
  subst hsv0 hdt0 hsl0
  obtain ⟨x2, hS4, hx2c, hlx2, n, -, hRX2⟩ :=
    hCS μ' v w s2 fm0 s' z (h1.trans hle) hvr hx1z hcx1.symm hzt
      hyruns hfm0 hRF.2 hst2 hFB hAF (hMF fm0 hfm0) hSK hFK hkeep hlx hLM hSL hAI hlogK
  -- `x2` is the `ret` that pops `c'`, from the same return state as the real one
  obtain ⟨v2, s22, s3', fm', ht', hfm', hk', hx2⟩ := vstep4_pop hS4 hzc (hx2c.trans hxcs)
  obtain ⟨hv2, hs22⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det ht ht'
  cases hv2; subst hs22
  have hcst : c.st = c'.st := hcc'.2.1
  have hfmeq : fm = fm' := by
    rw [hfm, hcst] at hfm'; exact (Framestack.Snoc.inj hfm').2
  subst hfmeq
  rw [← hcst] at hk'
  have h33 : s3 = s3' := hN5 p m file hctx.1 F _ c c' cs v s2 s3 s3' fm hxR rfl hcode ht hfm hcc' hk hk'
  subst h33
  have hnext : x2 = retLockNext z ⟨c.frm, cs, s3, z.log⟩ := by
    rw [hx2]; simp only [retLockNext, hzc, List.drop_one, List.tail_cons, hcc'.1]
  rw [← hnext]
  -- fact 2: the callee's rest returned `w`; the run continues in the caller's resumed segment
  have hrest : restL m o cl = .ret [] (.ok (.ret w), s') := by
    unfold restL; rw [hcl]; rfl
  refine .inr ⟨μ', _, _, evs, K', hRX2, hK'0, ?_, ?_⟩
  · rw [hrun, hK, restL_ret_resume m o clc hrest n K', FVM.T.prepend_nil]
  · rw [hx2c, hxcs]
    exact ResumeOK.mono hRes' (hμc.trans (h1.trans hle))
      (hxcx1.trans (hx1z.trans (VSteps4.single hS4))) (hx2c.trans hxcs |>.trans hxcs.symm)
      ((hlxc.trans hlx).trans hlx2)

end Equiv.Whole.PrefixLockRetLeg
