import FVM.Core.Trace.WP
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Trace.WP`

`vcgen` over `T` directly, the `wp` of halted and diverging runs, and the admissibility table of
the divergence postconditions: partial correctness, and an event predicate on every event
(`DivPost.always`) after a history that meets it, are admissible (so fixpoint induction proves
them); total correctness and eventful divergence (`DivPost.eventful`) are not.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Trace.WP

open FVM

inductive Ev where
  | puts
  | tick
  deriving DecidableEq, Repr

example : WPMonad (T Ev) (List Ev → Prop) (DivPost Ev) := inferInstance

/-! ## `wp` of runs -/

example (h : List Ev) : wp (T.ret [Ev.puts] 3) (fun a h' => a = 3 ∧ h' = h ++ [.puts])
    DivPost.total h := by simp

/-- A divergence postcondition reads the history followed by the run's events. -/
example : wp (T.div (Str.ofList [Ev.tick]) : T Ev Nat) (fun _ _ => False)
    (fun s => s 0 = some .puts ∧ s 1 = some .tick) [.puts] := by
  simp [Str.ofList]

/-- `vcgen` on a `T` computation: the history grows by the emitted events. -/
theorem two_events_spec :
    ⦃ fun h : List Ev => h = [] ⦄ (do T.emit Ev.tick; T.emit Ev.puts; pure 7 : T Ev Nat)
    ⦃ fun r h => r = 7 ∧ h = [.tick, .puts]; DivPost.total ⦄ := by
  vcgen
  all_goals simp_all

/-! ## Admissibility of the divergence postconditions -/

example (post : Nat → List Ev → Prop) (h : List Ev) :
    admissible (fun x : T Ev Nat => wp x post DivPost.partial h) := T.adm_wp_partial post h

example (post : Nat → List Ev → Prop) :
    admissible (fun x : T Ev Nat => wp x post (DivPost.always fun _ e => e = .puts) [.puts]) :=
  T.adm_wp_always post _ [.puts] (by simp)

example (post : Nat → List Ev → Prop) (h : List Ev) :
    ¬ admissible (fun x : T Ev Nat => wp x post DivPost.total h) := T.not_adm_wp_total post h

example (post : Nat → List Ev → Prop) (h : List Ev) :
    ¬ admissible (fun x : T Ev Nat => wp x post DivPost.eventful h) := T.not_adm_wp_eventful post h

/-! ## An event predicate on every event of every run, against `DivPost.always` alone -/

/-- Only `puts` is allowed. -/
abbrev G : Nat → Ev → Prop := fun _ e => e = .puts

example : SafeHist G [.puts, .puts] := by simp [G]
example : ¬ SafeHist G [.puts, .tick] := by simp [G]

/-- A run that halts after a bad event. -/
def bad : T Ev Unit := do T.emit .puts; T.emit .tick

/-- `DivPost.always G` alone accepts it: it constrains diverging runs only... -/
example : wp bad (fun _ _ => True) (DivPost.always G) [] := by simp [bad, T.emit]

/-- ...while `T.safePost G`, which also asks `G` of the final history, rejects it. -/
example : ¬ wp bad (T.safePost G fun _ _ => True) (DivPost.always G) [] := by
  simp [bad, T.emit]

/-- `T.wp_safe_iff` on a diverging run: `G` on every event is the divergence postcondition on the
history followed by the run's stream. -/
example : wp (T.div (Str.ofList [Ev.puts]) : T Ev Unit) (T.safePost G fun _ _ => True)
    (DivPost.always G) [.puts] :=
  (T.wp_safe_iff _ G _ [.puts]).mpr
    ⟨(SafeHist.append_iff_always (G := G) [.puts] [.puts]).mp (by simp [G]),
      fun _ _ h => by cases h⟩

/-- A run emitting only `puts` meets `G` on every event, proved by `vcgen`. -/
example : ⦃ fun h : List Ev => h = [] ⦄ (do T.emit Ev.puts; T.emit Ev.puts : T Ev Unit)
    ⦃ T.safePost G fun _ _ => True; DivPost.always G ⦄ := by
  vcgen
  simp_all

/-- `T.ret_spec`: `vcgen` reads a step given as a halted run. -/
example : ⦃ fun h : List Ev => h = [] ⦄ (T.ret [Ev.tick, .puts] 5 : T Ev Nat)
    ⦃ fun r h => r = 5 ∧ h = [.tick, .puts]; DivPost.total ⦄ := by
  vcgen
  simp_all

end FVM.Tests.Core.Trace.WP
