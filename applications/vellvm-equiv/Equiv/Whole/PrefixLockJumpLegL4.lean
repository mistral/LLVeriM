import Equiv.Whole.PrefixLockL4
import Equiv.Whole.PrefixLockJumpLegF4

/-!
# Layer 4: the jump leg at `Lk` (J)

This file proves `PrefixLockL4.leg_jump_stmt`. It uses `PrefixLockJumpLegF4`:

* `jump_leg` advances fact 1 (`R_F4X`) across the lock's jump `z → z'`, with the same `μ`, the
  same `restL`, the same `cl.s0`, `cv.s0` and `cv.dt`, the same globals and log. Otherwise
  LLVM2Lean's segment ends in UB (`LUb`), and its run of `main` is UB (`DoneL`).
* Fact 2 (the run) keeps its events and continuation `K`, because `restL` is unchanged.
* Fact 4 (`ResumeOK`) uses `ResumeOK.mono` at the same `μ` and callers (`JumpStep`). The jump is
  one `VStep4`: an empty code has no library head, and the globals are kept.

The stop leg needs no new proof. `prefixLock_of_legs` passes `stop_case` the projection
`Lk.lockAt` (`PrefixLockL4`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockJumpLegL4

open Equiv.Corr (CorrWith FnWit InF4D)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.TopLevel Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.ParamsV
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 NoLibHead)
open Equiv.Whole.GlueF1 (restL contL)
open Equiv.Whole.UBFreePrefixLockProofF4 (JumpStep DoneL)
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK LegCtx leg_jump_stmt)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A jump of the lock is one `VStep4` when it keeps the globals (an empty code has no library
head). -/
private theorem jumpStep_vsteps4 {q : mcfg dtyp} {F : FTab} {z z' : VPos} (h : JumpStep q F z z')
    (hg : z'.st.2.2 = z.st.2.2) : VSteps4 q F z z' :=
  .step ⟨.inl ⟨h.1, fun i c hc => by rw [h.2.1] at hc; cases hc⟩, hg⟩ (.refl _)

/-- The lock's own jump: a jump from `x` is one from `z` with `x`'s frame, state and log (as
`PrefixLockJumpF4`'s private `JumpStep.transport`). -/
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

/-- **The jump leg at `Lk`** (J): a jump of the lock keeps `Lk`, or LLVM2Lean's run of `main` is
UB. -/
theorem leg_jump : leg_jump_stmt := by
  intro p m file ws o f args hctx F genv x x' z _ hz hsim hJ
  have hC : CorrWith ws (Equiv.Corr.lower p) m := hctx.2.2.1
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hctx.1.1
  obtain ⟨μ, cv, cl, evs, K, hRX, hK0, hrun, hRes⟩ := hz
  -- the lock's own jump, from `z` (`jump_case_of_follow` transports `x`'s)
  obtain ⟨z', hJz⟩ : ∃ z', JumpStep (Equiv.Corr.lower p) F z z' :=
    jumpStep_transport hJ hsim.1 hsim.2.1 hsim.2.2.1
  rcases Equiv.Whole.PrefixLockJumpLegF4.jump_leg _ ws m F genv o hC hD hRX hJz with
    ⟨msg, s', hub⟩ | ⟨cv', cl', hRX', hrest, -, -, hs0, hcs0, hcdt, hg, hl⟩
  · refine .inl ⟨evs, msg, s', ?_⟩
    rw [hrun]
    unfold restL
    rw [hub]
    simp [contL, hK0]
  · refine .inr ⟨z', hJz, μ, cv', cl', evs, K, hRX', hK0, by rw [hrest]; exact hrun, ?_⟩
    rw [hs0, hcs0, hcdt, hJz.2.2]
    exact ResumeOK.mono hRes (Equiv.Bridge.MemMap.Le.refl μ) (jumpStep_vsteps4 hJz hg) hJz.2.2
      (hl ▸ LogExt.refl _)

end Equiv.Whole.PrefixLockJumpLegL4
