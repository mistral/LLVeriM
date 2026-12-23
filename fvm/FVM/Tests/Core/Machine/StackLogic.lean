import Std.WP
import Std.Tactic.Do
import FVM.Core.Machine.StackLogic

/-!
# Tests for `FVM.Core.Machine.StackLogic`

Two bases with a view and a logic, both in the machine layer:
* `M := SemB String Nat Option` (positions `Unit`, `holds P ()` is `P`);
* `L := SemB String Nat (LogBase Nat)` (positions `List Nat × Unit`, the event log in
  the base's state; `holds P (h, ())` is `P h`, through the `StateT` lift of the logic).

On both: the `wp` of `SemB` is the base's `wp` of the run (`SemB.wp_eq_run`); a triple read at
every state and position (`SemB.triple_iff_holds`), used to prove one by computation; the `wp` of a
terminated run and of a run without a result, read off the view (`SemB.holds_wp_of_view_some`,
`_none`); `vcgen` on `stuck`, alone and behind a guard, under total correctness
(`SemB.stuck_spec_total`), whose precondition `⊥` is exact (the `wp` holds at no position).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Machine.StackLogic

open FVM

/-! ## The `Option` base -/

abbrev M := SemB String Nat Option

/-- Count a step, throw on `0`, else return the predecessor. -/
def dec (n : Nat) : M Nat := do
  modify (· + 1)
  if n = 0 then throw "zero" else pure (n - 1)

example (x : M Nat) (post : Nat → Nat → Prop) (EU : String → Nat → Prop) (Q : Unit → Prop)
    (s : Nat) : wp x post (EU, Q) s = wp (x.run s) (fun p => pushExcept post EU p.1 p.2) Q :=
  SemB.wp_eq_run x post EU Q s

/-- A triple proved through the view: from every state, `dec 3` returns `2` one step later. -/
example : Triple (dec 3) (fun _ => True) (fun r s => r = 2 ∧ 1 ≤ s) (fun _ _ => False, fun _ => False) :=
  (SemB.triple_iff_holds _ _ _ _ _).2 fun s i _ =>
    (SemB.holds_wp_of_view_some (dec 3) (fun r s => r = 2 ∧ 1 ≤ s) (fun _ _ => False)
      (fun _ => False) (i := i) (s' := s + 1) (j := ()) (r := .ok 2) rfl).2 (⟨rfl, Nat.le_add_left 1 s⟩ : 2 = 2 ∧ 1 ≤ s + 1)

/-- An outcome's `wp` is the outcome postcondition, in the state at the throw. -/
example (s : Nat) (EU : String → Nat → Prop) :
    wp (dec 0) (fun _ _ => False) (EU, fun _ => False) s ↔ EU "zero" (s + 1) :=
  SemB.holds_wp_of_view_some (dec 0) _ EU _ (i := ()) (j := ()) rfl

/-- `stuck` has no result: its `wp` does not read the postconditions. -/
example (post post' : Nat → Nat → Prop) (EU EU' : String → Nat → Prop) (Q : Unit → Prop) :
    wp (stuck : M Nat) post (EU, Q) 0 ↔ wp (stuck : M Nat) post' (EU', Q) 0 :=
  SemB.holds_wp_of_view_none (B := Option) (x := stuck) (s := 0) (i := ())
    (ResultView.view_stuck _) _ _ _ _ Q

/-- `vcgen` on `stuck` under total correctness: the verification condition is that the path is
unreachable (here the precondition is `False`). -/
example : Triple (stuck : M Nat) (fun _ => False) (fun _ _ => True)
    (fun _ _ => False, ResultView.Logic.total Option) := by
  vcgen
  all_goals simp_all

/-- `vcgen` through a guard: `stuck` is only reached when `n = 0`, excluded by the precondition. -/
example (n : Nat) : Triple (if n = 0 then stuck else dec n : M Nat) (fun _ => 0 < n)
    (fun r _ => r + 1 = n) (fun _ _ => False, ResultView.Logic.total Option) := by
  simp only [dec]
  vcgen
  all_goals simp_all
  omega

/-- The precondition `⊥` loses nothing: under `total` no state satisfies the `wp` of `stuck`
(`ResultView.Logic.wp_total` on a run without a result, `ResultView.view_stuck`). -/
example (post : Nat → Nat → Prop) (EU : String → Nat → Prop) (s : Nat) :
    ¬ wp (stuck : M Nat) post (EU, ResultView.Logic.total Option) s := fun h => by
  rw [SemB.wp_eq_run] at h
  exact ResultView.Logic.wp_total (B := Option) (i := ()) _ h (ResultView.view_stuck _)

/-! ## The log base `LogBase Nat` -/

abbrev L := SemB String Nat (LogBase Nat)

/-- Log `n` in the base, count a step, then as `dec`. -/
def decL (n : Nat) : L Nat := do
  monadLift (modify (· ++ [n]) : LogBase Nat Unit)
  modify (· + 1)
  if n = 0 then throw "zero" else pure (n - 1)

example (x : L Nat) (post : Nat → Nat → List Nat → Prop) (EU : String → Nat → List Nat → Prop)
    (Q : Unit → Prop) (s : Nat) :
    wp x post (EU, Q) s = wp (x.run s) (fun p => pushExcept post EU p.1 p.2) Q :=
  SemB.wp_eq_run x post EU Q s

/-- A triple read at the lifted positions: from every state and log, `decL 3` returns `2` with `3`
logged. -/
example : Triple (decL 3) (fun _ _ => True) (fun r _ h => r = 2 ∧ h.getLast? = some 3)
    (fun _ _ _ => False, fun _ => False) := by
  refine (SemB.triple_iff_holds _ _ _ _ _).2 fun s i _ => ?_
  obtain ⟨h, u⟩ := i
  exact (SemB.holds_wp_of_view_some (B := LogBase Nat) (decL 3)
    (fun r _ (h : List Nat) => r = 2 ∧ h.getLast? = some 3) (fun _ _ _ => False) (fun _ => False)
    (i := (h, u)) (s' := s + 1) (j := (h ++ [3], ())) (r := .ok 2) rfl).2
    (⟨rfl, List.getLast?_concat⟩ : 2 = 2 ∧ List.getLast? (h ++ [3]) = some 3)

/-- An outcome's `wp` is the outcome postcondition at the log at the throw. -/
example (s : Nat) (h : List Nat) (EU : String → Nat → List Nat → Prop) :
    wp (decL 0) (fun _ _ _ => False) (EU, fun _ => False) s h ↔ EU "zero" (s + 1) (h ++ [0]) :=
  SemB.holds_wp_of_view_some (B := LogBase Nat) (decL 0) _ EU _ (i := (h, ()))
    (j := (h ++ [0], ())) rfl

example (post post' : Nat → Nat → List Nat → Prop) (EU EU' : String → Nat → List Nat → Prop)
    (Q : Unit → Prop) (h : List Nat) :
    wp (stuck : L Nat) post (EU, Q) 0 h ↔ wp (stuck : L Nat) post' (EU', Q) 0 h :=
  SemB.holds_wp_of_view_none (B := LogBase Nat) (x := stuck) (s := 0) (i := (h, ()))
    (ResultView.view_stuck _) _ _ _ _ Q

/-- `vcgen` on `stuck` at the lifted base: the same specification applies. -/
example : Triple (stuck : L Nat) (fun _ _ => False) (fun _ _ _ => True)
    (fun _ _ _ => False, ResultView.Logic.total (LogBase Nat)) := by
  vcgen
  all_goals simp_all

example (n : Nat) : Triple (if n = 0 then stuck else decL n : L Nat) (fun _ _ => 0 < n)
    (fun r _ h => r + 1 = n ∧ h.getLast? = some n)
    (fun _ _ _ => False, ResultView.Logic.total (LogBase Nat)) := by
  simp only [decL]
  vcgen
  all_goals simp_all
  omega

end FVM.Tests.Core.Machine.StackLogic
