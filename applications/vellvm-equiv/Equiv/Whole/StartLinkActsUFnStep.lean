import Equiv.Whole.StartLinkActsU
import Equiv.Whole.StartLinkActsULeave
import Equiv.Whole.UBFreeOracleIndepARootOff

/-!
# The start link: `activeActsU`'s `fnStep` arm

Proves
`StartLinkActsU.FnStepArm` with no premise beyond the arm's own binders.

* `rets_fnStepFn`: whatever a function frame's step continues with (`.inl`) or suspends at a call
  (`.inr (.inr (_, ·))`) is a function frame (`takeJump` and the call's suspension build `.fn`).
* `fnStepArm`: lengths from `StartLinkActsULeave.fnStep_ok` (a return pops one active function and
  one activation, anything else keeps both); the suspended frame is `.fn`, so `fnCount` goes up by
  one and `SuspOk` is kept.
-/

namespace Equiv.Whole.StartLinkActsUFnStep
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept Equiv.Whole
set_option autoImplicit false

/-- What a function frame's step continues with or suspends is a function frame. -/
def StepFn : StepRes → Prop
  | .inl f => ∃ ff, f = .fn ff
  | .inr (.inl _) => True
  | .inr (.inr (_, f)) => ∃ ff, f = .fn ff

section
variable [Who]

theorem rets_takeJumpFn (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Rets (fun f : CallFrame => ∃ ff, f = .fn ff) (takeJump fn fr ρ vis pushed j : M CallFrame) := by
  unfold takeJump
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure ⟨_, rfl⟩

theorem rets_fnStepFn (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Rets StepFn (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure ⟨_, rfl⟩
    | exact Rets.pure trivial
    | exact UBFreeOracleIndepAStack.rets_mono (UBFreeOracleIndepAStack.rets_leave _ _ _)
        fun y hy => by subst hy; trivial
    | exact Rets.bind_of (rets_takeJumpFn _ _ _ _ _ _) fun x hx => Rets.pure hx
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))
end

open Equiv.Whole.StartLinkActsU (DepthInv SuspOk lenP FnStepArm)
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)

/-- **`FnStepArm`**: a defined function's step keeps the depth invariant. -/
theorem fnStepArm : FnStepArm := by
  intro m f args o _ fr st s _ hD l y s' hrun x' hx
  letI : Who := Who.main
  obtain ⟨hS, hL⟩ := hD
  simp only [lenP, Prod.mk.injEq] at hL
  obtain ⟨hpop, hkeep⟩ := StartLinkActsULeave.fnStep_ok hrun
  have hF := rets_fnStepFn {} m fr o s l y s' hrun
  rcases y with g | r | ⟨c, g⟩
  · obtain ⟨ff, rfl⟩ := hF
    obtain ⟨h1, h2⟩ := hkeep (fun r h => nomatch h)
    cases hx
    exact ⟨hS, by simp only [lenP, h1, h2, hL]⟩
  · obtain ⟨h1, h2⟩ := hpop r rfl
    cases hx
    exact ⟨hS, by simp only [lenP, h1, h2, hL]; simp⟩
  · obtain ⟨ff, rfl⟩ := hF
    obtain ⟨h1, h2⟩ := hkeep (fun r h => nomatch h)
    cases hx
    exact ⟨hS, by simp only [lenP, fnCount, h1, h2, hL]⟩
end Equiv.Whole.StartLinkActsUFnStep
