import FVM.Core.Trace.Activation
import FVM.Tests.Core.Trace.Step
import FVM.Tests.Core.Trace.StepActivation

/-!
# Tests for `FVM.Core.Trace.Activation`

* `puts; spin` (`FVM.Tests.Core.Trace.Step`) as one activation at depth `0` that owes progress:
  after `puts` it diverges silently, and its run in `T` keeps exactly the event before the silent
  suffix (`run_eq_of_silentAbove`, `ActSilentDiv.run_div`).
* **A silent divergence of an activation is a property of the step sequence, not of the run's
  value** (`actSilentDiv_not_decided_by_run`, `actSilentDiv_not_a_wp`). In `Toy`
  (`FVM.Tests.Core.Trace.StepActivation`), `a` waits on an exempt callee that spins and `b` spins
  itself: both runs are `div Str.empty`, yet `b` diverges silently in an activation that owes
  progress and `a` does not. So no predicate of the run's value, in particular no `wp` on the
  run, decides `ActSilentDiv`. The library does not state this; these tests pin it.
-/

open Std.WP

namespace FVM.Tests.Core.Trace.Activation

open FVM FVM.TStep FVM.Tests.Core.Trace.Step FVM.Tests.Core.Trace.StepActivation

/-- After `puts`, the step sequence is silent forever and stays at depth `0`. -/
theorem putsSpin_silentAbove : TStep.SilentAbove putsSpinSt (fun _ => 0) 0 true :=
  TStep.SilentAbove.coinduct putsSpinSt (fun _ => 0) 0 (· = true)
    (fun _ h => ⟨true, by subst h; rfl, Nat.le_refl _, rfl⟩) _ rfl

example : putsSpinSt.run false = .div (Str.ofList [.puts]) :=
  TStep.run_eq_of_silentAbove (.single rfl) putsSpin_silentAbove

/-- What the silent divergence of the activation implies for the run: a divergence with a finite
trace. -/
example : ∃ t, putsSpinSt.run false = .div (Str.ofList t) :=
  TStep.ActSilentDiv.run_div (dep := fun _ => 0) (owes := fun _ _ => True)
    (exempt := fun _ _ => False) (rd := .direct)
    ⟨0, [.puts], true, .single rfl, Nat.le_refl _, trivial, putsSpin_silentAbove,
      fun ⟨_, _, _, _, _, _, h, _⟩ => h⟩

/-! ## Not a property of the run's value -/

theorem run_a : Toy.st.run .a = .div Str.empty :=
  (run_eq_bot_iff _ _).mpr Toy.a_silent.silentForever

theorem run_b : Toy.st.run .b = .div Str.empty :=
  (run_eq_bot_iff _ _).mpr (silentForever_of_cycle (dep := Toy.dep) (n := 1) (by decide) rfl)

/-- **A silent divergence of an activation is a property of the step sequence, not of the run's
value.** `a` and `b` have the same run, `div Str.empty`, yet `ActSilentDiv` holds at `b` and fails
at `a`, under either reading. So no predicate of the run's value decides it. -/
theorem actSilentDiv_not_decided_by_run (rd : Excuse) :
    ¬ ∃ Φ : T Nat Unit → Prop,
      ∀ x, ActSilentDiv Toy.st Toy.dep Toy.owes Toy.exempt rd x ↔ Φ (Toy.st.run x) := by
  rintro ⟨Φ, h⟩
  have hb := (h .b).mp (Toy.b_actSilentDiv rd)
  rw [run_b, ← run_a] at hb
  exact Toy.a_not_actSilentDiv rd ((h .a).mpr hb)

/-- **In particular `ActSilentDiv` is not a `wp` on the run**: whatever the postcondition, the
divergence postcondition and the history, the `wp` does not say that no activation diverges
silently. -/
theorem actSilentDiv_not_a_wp (rd : Excuse) (post : Unit → List Nat → Prop) (D : DivPost Nat)
    (h : List Nat) :
    ¬ ∀ x, ¬ ActSilentDiv Toy.st Toy.dep Toy.owes Toy.exempt rd x ↔ wp (Toy.st.run x) post D h :=
  fun hw => actSilentDiv_not_decided_by_run rd
    ⟨fun y => ¬ wp y post D h, fun x => Classical.not_not.symm.trans (not_congr (hw x))⟩

/-- `a`'s run, like `b`'s (`run_b`), diverges with a finite trace. -/
example : ∃ t, Toy.st.run .a = .div (Str.ofList t) := ⟨[], run_a⟩

end FVM.Tests.Core.Trace.Activation
