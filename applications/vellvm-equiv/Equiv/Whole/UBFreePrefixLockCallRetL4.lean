import Equiv.Whole.UBFreePrefixLockCallRet
import Equiv.Whole.UBFreePrefixLockCallTarget
import Equiv.Whole.PrefixLockL4

/-!
# Layer 4, legs C (call) and R (ret): LLVM2Lean's side

The call leg itself is `PrefixLockCallLegL4.leg_call`.
Fact 2 of the lock state is `runL m f args o = prepend evs (restL m o cl >>= K)`.

* At a call (leg C), `StepF3G`'s alternative 4 gives `cl.run X = thenL (X ⟨.fn g, …⟩ …) (kL X)`. The
  lock moves to the callee's entry segment `entryL4 … g fng vs s1 n`, and the continuation grows to
  `resumeK m o cl kL K`: `restL_call_resumeK`.
* At the return (leg R), the caller's resumed segment `{cl with run := kL · (.ret w) s2}` under `K`
  is `resumeK m o cl kL K` at `(.ok (.ret w), s2)`: `restL_resume_resumeK`.
* `resumeK` (`PrefixLockL4`) stops at an error; this agrees with `K` when `K` passes errors through.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreePrefixLockCallRetL4

open LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (SegL restL contL thenL entryL callL)
open Equiv.Whole.GlueF4 (entryL4 restL_entryL4)
open Equiv.Whole.PrefixLockL4 (resumeK)

set_option autoImplicit false

/-- **Fact 2 across a call (leg C)**: if the caller's segment calls `g` from `s1` and goes on with
`kL` (`StepF3G`'s alternative 4), and LLVM2Lean's call of `g` is its entry segment's rest
(`GlueF3.callL_eqR`'s premises), then the caller's rest under `K` is the callee's entry segment's
rest under `resumeK m o cl kL K`. -/
theorem restL_call_resumeK (m : Module) (o : Orc) {cl : SegL} {g : FnId} {fng : Func}
    {vs : List Val} {tys : List Ty} {s1 : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hL : ∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X))
    (n : Nat) (hc : callL m o g vs tys s1 = restL m o (entryL m o g fng vs s1 n))
    (K : Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St))
    (hK : ∀ e s, K (.error e, s) = .ret [] (.error e, s)) :
    restL m o cl >>= K = restL m o (entryL4 m o g fng vs s1 n) >>= resumeK m o cl kL K := by
  letI : Who := Who.main
  rw [restL_entryL4, ← hc]
  unfold restL
  rw [hL]
  unfold thenL callL
  simp only [bind_assoc]
  congr 1
  funext p
  obtain ⟨r, s2⟩ := p
  cases r with
  | ok r => simp only [resumeK, bind_assoc]
  | error e => simp [contL, resumeK, hK]

/-- **Fact 2 at the resume (leg R)**: the caller's resumed segment, run under `K`, is `resumeK`'s
`ok` branch. -/
theorem restL_resume_resumeK (m : Module) (o : Orc) (cl : SegL)
    (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St))
    (w : Ret) (s2 : St) (n : Nat)
    (K : Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St)) :
    restL m o { cl with run := fun X => kL X w s2, fuel := n } >>= K =
      resumeK m o cl kL K (.ok w, s2) := rfl

/-- **Fact 2 at the callee's return (leg R)**: if the callee's rest ends in `ok w` after events
`l` (the callee returned), the callee's rest under `resumeK` is `l` then the caller's resumed segment
under `K`. -/
theorem restL_ret_resumeK (m : Module) (o : Orc) {cle : SegL} (cl : SegL)
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    {l : List Event} {w : Ret} {s2 : St} (h : restL m o cle = .ret l (.ok w, s2)) (n : Nat)
    (K : Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St)) :
    restL m o cle >>= resumeK m o cl kL K =
      T.prepend l (restL m o { cl with run := fun X => kL X w s2, fuel := n } >>= K) := by
  rw [h, T.ret_bind, restL_resume_resumeK]

end Equiv.Whole.UBFreePrefixLockCallRetL4
