import Equiv.Whole.PrefixLockRetLeg
import Equiv.Whole.PrefixLockGenRetStep
import Equiv.Whole.PrefixLockGenJumpLeg

/-!
# The return leg at `LkJ J`

`PrefixLockRetLeg.leg_ret` over an abstract position invariant `J`: `leg_ret_gen` proves
`PrefixLockGen.leg_ret_gen_stmt Kp J` from an `ExactThread` for `J` and the named premise N5
(`PrefixLockRetLeg.RetResumeN5`, about Vellvm only), using
`PrefixLockGenRetStep.ret_step4XJ_gen` for `ret_step4X_gen`. Its pop premise `hpop` is
`ExactThread.pop` at the same `μ`. The context `Ctx` is not read: a pop is a memory frame, not a
`VStep4` carry. `ResumeOKJ.mono` is `PrefixLockGenJumpLeg`'s.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenRetLeg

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
open Equiv.Whole.UBFreePrefixLockProofF4 (DoneL SimPos CallerSim CallersSim RetStep)
open Equiv.Whole.UBFreePrefixLockCallRet (retLockNext)
open Equiv.Whole.PrefixLockL4 (resumeK KL)
open Equiv.Whole.PrefixLockExactThread (ExactThread)
open Equiv.Whole.PrefixLockGen (PosInv LkJ ResumeOKJ leg_ret_gen_stmt)
open Equiv.Whole.PrefixLockRetLeg (RetResumeN5 not_bad_nil vstep4_pop restL_ret_resume)
open Equiv.Whole.PrefixLockGenJumpLeg (ResumeOKJ.mono)
open LLVM2Lean.IR (Module St Ret CallTarget M Event Outcome Label Env)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The return leg at `LkJ J`** (R), from an `ExactThread` for `J` (its pop) and `RetResumeN5` at reachable
returns of programs in the setting. -/
theorem leg_ret_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hT : ∀ p F, ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    (hCL : Equiv.Whole.PrefixLockGen.CtxLock Kp Ctx)
    (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F, RetResumeN5 p F) :
    leg_ret_gen_stmt Kp J := by
  intro p m file ws o f args hctx F genv x x' z hx hz hsim hR _
  have hCz : Ctx (Equiv.Corr.lower p) F z := hCL p m file F x z hctx.1 hctx.2.1 hx hsim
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
  rcases Equiv.Whole.PrefixLockGenRetStep.ret_step4XJ_gen J (Equiv.Corr.lower p) ws m F genv o hC hD
      (Ss := fun a b => a = b) (R := fun _ _ _ _ => False) hRX hzt ht rfl
      (fun _ _ hp h => (hT p F).pop (Equiv.Bridge.MemMap.Le.refl _) hp h)
      (fun ρ _ _ hLL hPB h hp x2 hs hlen hlog =>
        (hT p F).pop (Equiv.Bridge.MemMap.Le.refl _) hp
          ((hT p F).step hCz hs (fun i c h => by rw [hzt] at h; cases h) (fun h => by omega) hlog
            hLL hPB h)) with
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
    exact ResumeOKJ.mono hRes' (hμc.trans (h1.trans hle))
      (hxcx1.trans (hx1z.trans (VSteps4.single hS4))) (hx2c.trans hxcs |>.trans hxcs.symm)
      ((hlxc.trans hlx).trans hlx2)

end Equiv.Whole.PrefixLockGenRetLeg
