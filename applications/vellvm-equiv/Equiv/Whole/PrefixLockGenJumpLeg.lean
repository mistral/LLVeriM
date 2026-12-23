import Equiv.Whole.PrefixLockGenJump

/-!
# The jump leg at `LkJ J`

`PrefixLockJumpLegL4.leg_jump` over an abstract position invariant `J`: `leg_jump_gen` proves
`PrefixLockGen.leg_jump_gen_stmt Kp J` from an `ExactThread` for `J` and the lock's context
(`CtxLock Kp Ctx`). The proof is `leg_jump`'s, with `PrefixLockGenJump.jump_leg_gen`'s carry premise
discharged by `ExactThread.step` at the lock's position `z`. The step is a terminator (`code = []`),
it pushes no frame, and it keeps the log.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenJumpLeg

open Equiv.Corr (CorrWith FnWit InF4D)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.TopLevel Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VCaller LogExt)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 NoLibHead)
open Equiv.Whole.GlueF1 (restL contL)
open Equiv.Whole.UBFreePrefixLockProofF4 (JumpStep DoneL)
open Equiv.Whole.PrefixLockL4 (KL)
open Equiv.Whole.PrefixLockExactThread (ExactThread)
open Equiv.Whole.PrefixLockGen (PosInv LkJ ResumeOKJ CtxLock leg_jump_gen_stmt)
open LLVM2Lean.IR (Module)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`ResumeOKJ` is monotone** (`PrefixLockL4.ResumeOK.mono` at `J`; the same proof). -/
theorem ResumeOKJ.mono {J : PosInv} {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {μ μ' : Equiv.Bridge.MemMap} {z z' : VPos} {cs : List VCaller}
    {sv0 : FusedS} {dt0 : dtyp} {sl0 : LLVM2Lean.IR.St} {K : KL}
    (h : ResumeOKJ J q ws m F genv o μ z cs sv0 dt0 sl0 K) (hμ : μ.Le μ') (hs : VSteps4 q F z z')
    (hc : z'.callers = z.callers) (hl : LogExt z.log z'.log) :
    ResumeOKJ J q ws m F genv o μ' z' cs sv0 dt0 sl0 K := by
  match cs, h with
  | [], _ => trivial
  | _ :: _, ⟨μc, μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, K', h1, hx1, hcx, hlx, rest⟩ =>
    exact ⟨μc, μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, K', h1.trans hμ, hx1.trans hs,
      hcx.trans hc.symm, hlx.trans hl, rest⟩

/-- A jump of the lock is one `VStep4` when it keeps the globals (an empty code has no library
head). -/
private theorem jumpStep_vstep4 {q : mcfg dtyp} {F : FTab} {z z' : VPos} (h : JumpStep q F z z')
    (hg : z'.st.2.2 = z.st.2.2) : VStep4 q F z z' :=
  ⟨.inl ⟨h.1, fun i c hc => by rw [h.2.1] at hc; cases hc⟩, hg⟩

/-- The lock's own jump: a jump from `x` is one from `z` with `x`'s frame, state and log (as
`PrefixLockJumpLegL4`'s private `jumpStep_transport`). -/
private theorem jumpStep_transport {q : mcfg dtyp} {F : FTab} {x x' z : VPos} (h : JumpStep q F x x')
    (ht : x.top = z.top) (hs : x.st = z.st) (hl : x.log = z.log) :
    ∃ z', JumpStep q F z z' := by
  obtain ⟨hv, hc, hcs⟩ := h
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  cases hv with
  | instr fr i c cs s s' log log' hc' _ _ _ => rw [hc'] at hc; cases hc
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc' _ _ _ _ _ _ => rw [hc'] at hc; cases hc
  | ret fr c cs s s2 s3 log v fm _ _ _ _ => exact absurd hcs (by simp)
  | jump fr cs s s' s'' log tgt b hc' ht hf hp =>
    exact ⟨_, .jump fr zc s s' s'' log tgt b hc' ht hf hp, hc', rfl⟩

/-- **The jump leg at `LkJ J`**: given an `ExactThread` for `J` and the lock's context, a jump of
the lock keeps `LkJ J`, or LLVM2Lean's run of `main` is UB. -/
theorem leg_jump_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hT : ∀ p F, ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    (hCL : CtxLock Kp Ctx) : leg_jump_gen_stmt Kp J := by
  intro p m file ws o f args hctx F genv x x' z hx hz hsim hJ
  have hC : CorrWith ws (Equiv.Corr.lower p) m := hctx.2.2.1
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hctx.1.1
  have hCz : Ctx (Equiv.Corr.lower p) F z := hCL p m file F x z hctx.1 hctx.2.1 hx hsim
  obtain ⟨μ, cv, cl, evs, K, hRX, hK0, hrun, hRes⟩ := hz
  obtain ⟨z', hJz⟩ : ∃ z', JumpStep (Equiv.Corr.lower p) F z z' :=
    jumpStep_transport hJ hsim.1 hsim.2.1 hsim.2.2.1
  have hcarry : z'.st.2.2 = z.st.2.2 → z'.log = z.log →
      ∀ mem ρ, Equiv.Whole.RelF4.LocalsLiveF4 μ z ρ mem → Equiv.Ops.ProvBound μ z.st.1 →
        J (Equiv.Corr.lower p) μ z mem → J (Equiv.Corr.lower p) μ z' mem :=
    fun hg hl mem ρ hLL hPB h => (hT p F).step hCz (jumpStep_vstep4 hJz hg)
      (fun i c hc => by rw [hJz.2.1] at hc; cases hc)
      (fun hlen => by rw [hJz.2.2] at hlen; omega) hl hLL hPB h
  rcases Equiv.Whole.PrefixLockGenJump.jump_leg_gen J _ ws m F genv o hC hD hRX hJz hcarry with
    ⟨msg, s', hub⟩ | ⟨cv', cl', hRX', hrest, -, -, hs0, hcs0, hcdt, hg, hl⟩
  · refine .inl ⟨evs, msg, s', ?_⟩
    rw [hrun]
    unfold restL
    rw [hub]
    simp [contL, hK0]
  · refine .inr ⟨z', hJz, μ, cv', cl', evs, K, hRX', hK0, by rw [hrest]; exact hrun, ?_⟩
    rw [hs0, hcs0, hcdt, hJz.2.2]
    exact ResumeOKJ.mono hRes (Equiv.Bridge.MemMap.Le.refl μ)
      (.step (jumpStep_vstep4 hJz hg) (.refl _)) hJz.2.2 (hl ▸ LogExt.refl _)

end Equiv.Whole.PrefixLockGenJumpLeg
