import FVM.Core.Trace.Classify
import FVM.Core.Trace.StepActivation

/-!
# What silent divergence of an activation implies for the run in `T`

Silent divergence of an activation (`ActSilentDiv`) is a property of the step sequence, and the
per-activation rule a theorem about it, both without `T` (`FVM.Core.Trace.StepActivation`). This
module shows what such a divergence implies for the run's value, the least fixpoint in `T`
(`TStep.run`, `FVM.Core.Trace.Classify`): the run diverges with exactly the events emitted before
the silent part (`run_eq_of_silentAbove`, `ActSilentDiv.run_div`; docs: trace layer, "Silent
divergence of an activation"). The converse does not hold: the run's value records no depths.
-/

namespace FVM

namespace TStep

variable {E S R : Type} {st : TStep E S R} {dep : S → Nat}

/-- **The events a silent divergence keeps**: if the step sequence from `x₀` reaches, after the
events `t`, a state from which the activation at depth `k` is silent forever above its depth, the
run's value is a divergence whose trace is exactly `t`. -/
theorem run_eq_of_silentAbove {k : Nat} {x₀ x : S} {t : List E}
    (hstar : Star st x₀ t x) (hsil : SilentAbove st dep k x) :
    st.run x₀ = .div (Str.ofList t) := by
  rw [run_of_star st hstar, (run_eq_bot_iff st x).mpr hsil.silentForever]; rfl

/-- Silent divergence of an activation implies that the run's value is a divergence with a finite
trace. -/
theorem ActSilentDiv.run_div {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S}
    (h : ActSilentDiv st dep owes exempt rd x₀) : ∃ t, st.run x₀ = .div (Str.ofList t) :=
  run_div_of_reachesSilentDiv st (ActSilentDiv.reachesSilentDiv h)

end TStep

end FVM
