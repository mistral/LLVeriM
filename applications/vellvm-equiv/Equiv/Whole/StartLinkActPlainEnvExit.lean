import Equiv.Whole.StartLinkActPlainNFKit

/-!
# EnvNF (d1): `envStep`'s exit branch with no exit handler

In `EnvNF_stmt` (`StartLinkActPlainDefs`), a frame in exit processing (`e.exit = some how`) steps by
`exitStep m e how`. With no exit handler left (`s.atexit.handlers = []`) it reads the state and:

* `how = .main`: `throwIllFormed` (no ok run);
* `how = .ret v`: returns `.inr (.inl (.ret v))`;
* `how = .status c`: throws `.exit c` (no ok run).

`exitStep_nil_run`: an ok run leaves the state as it was and returns `.inr (.inl r)`. So the
flags are kept and the frame returns. No premise; std-3, no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlainEnvExit

/-- **`exitStep` with no exit handler**: an ok run keeps the state and returns. -/
theorem exitStep_nil_run (m : Module) (e : EnvFrame) (how : EnvExit) (o : Orc) (s : St)
    (l : List Event) (y : StepRes) (s' : St) (hh : s.atexit.handlers = [])
    (hr : (letI : Who := Who.main; (exitStep (H := Mem) m e how : M StepRes)).run o s =
      .ret l (.ok y, s')) :
    s' = s ∧ ∃ r, y = .inr (.inl r) := by
  letI : Who := Who.main
  unfold exitStep at hr
  obtain ⟨l₁, a, s₁, l₂, h₁, h₂⟩ := run_bind_ok_inv hr
  rw [run_get] at h₁
  cases h₁
  simp only [hh] at h₂
  cases how with
  | main =>
    change (throw (Outcome.illFormed _) : M StepRes).run o s = _ at h₂
    cases h₂
  | ret v => cases h₂; exact ⟨rfl, _, rfl⟩
  | status c => cases h₂

end Equiv.Whole.StartLinkActPlainEnvExit
