import Equiv.Whole.StartLinkActsU
import Equiv.Whole.StartLinkActsULeave
import Equiv.Whole.ArgvStrShape

/-!
# The `fnResume` arm of `DepthInv`

`StartLinkActsU.FnResumeArm` (the invariant and assembly). A result comes back to
a suspended defined function's frame `.ret r (.fn fr :: st)`, where `DepthInv` gives
`SuspOk st` and both lengths `fnCount st + 1`.

* A resume that goes on (`.inl c`) keeps both lengths
  (`StartLinkActsULeave.fnResume_ok`), and `c` is a function frame (`fnResume_inl_fn`: both the
  `.inst` continuation and `takeJump`, at a normal or a landing-pad target, give `.fn`); the
  machine runs `.exec (.fn _) st`, whose row is `fnCount st + 1`.
* One that unwinds past the frame (`.inr r'`) pops one active function and one activation
  (`fnResume_ok`); the machine returns `.ret r' st`, whose row is `fnCount st`.

`SuspOk st` is unchanged in both cases. No premise.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)

namespace Equiv.Whole.StartLinkActsU
set_option autoImplicit false

section
variable {H : Type} [LHeap H] [Who]

/-- **A resume that goes on continues a function frame**, whatever the result (`.ret` or
`.unwind` caught by a landing pad). -/
theorem fnResume_inl_fn (m : Module) (fr : FnFrame) (r : Ret) :
    Rets (fun x => ∀ c, x = Sum.inl c → ∃ fr', c = CallFrame.fn fr')
      (fnResume (H := H) m fr r) := by
  unfold fnResume
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure (fun _ h => by cases h; exact ⟨_, rfl⟩)
    | exact Rets.pure (fun _ h => by cases h)
    | exact Rets.bind_of (ArgvStrEq.takeJump_shape _ _ _ _ _ _) fun _ ⟨_, h⟩ =>
        h ▸ Rets.pure (fun _ h' => by cases h'; exact ⟨_, rfl⟩)
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

end

/-- **The `fnResume` arm** of `DepthInv` (module docstring). -/
theorem fnResumeArm : FnResumeArm := by
  intro m f args o _hC r fr st s _hx hD l y s' hy x' hx'
  letI : Who := Who.main
  obtain ⟨hS, hl⟩ := hD
  simp only [SuspOk] at hS
  simp only [lenP, fnCount, Prod.mk.injEq] at hl
  obtain ⟨hkeep, hpop⟩ := StartLinkActsULeave.fnResume_ok hy
  rcases y with c | r'
  · obtain ⟨fr', rfl⟩ := fnResume_inl_fn m fr r o s l _ s' hy c rfl
    simp only [FVM.retK, Sum.inl.injEq] at hx'
    subst hx'
    obtain ⟨h1, h2⟩ := hkeep _ rfl
    refine ⟨hS, ?_⟩
    simp only [lenP, Prod.mk.injEq]
    omega
  · simp only [FVM.retK, Sum.inl.injEq] at hx'
    subst hx'
    obtain ⟨h1, h2⟩ := hpop _ rfl
    refine ⟨hS, ?_⟩
    simp only [lenP, Prod.mk.injEq]
    omega

end Equiv.Whole.StartLinkActsU
