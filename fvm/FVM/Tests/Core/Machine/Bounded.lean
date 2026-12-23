import Std.WP
import Std.Tactic.Do
import FVM.Core.Iteration.Fuel
import FVM.Core.Machine.View
import FVM.Core.Machine.Stack
import FVM.Core.Machine.StackLogic
import FVM.Core.Machine.Bounded

/-!
# Tests for `FVM.Core.Machine.Bounded`

The machine layer has no trace base, so the bases here are `Option` ones:
* `M := SemB String Nat Option`: a loop counting its steps in the state;
* `L := SemB String Nat (LogBase Nat)`: the same loop logging each step on the
  base, whose view and logic are the `StateT` lifts (positions `List Nat × Unit`).

On both: bounded runs, terminated or out of fuel (`#guard`); a bug found within the bound is the
loop's (`SemB.bounded_bug_real`); a bounded result is the loop's (`SemB.run_iter_of_iterFuel`), and
a property of every bounded result holds of every loop run that exits within the bound
(`SemB.bounded_sound`); bounded = full when the bound covers every state and position
(`SemB.iter_eq_iterFuel_of_ret`); the unwinding assertion (`SemB.iter_of_iterFuel_total`): the
loop's triple from a total triple of the unrolling with fuel 4, with no invariant, proved by
computation on `Option` and by `vcgen` on both bases (`stuck` through `SemB.stuck_spec_total`). On
`L`, the view form is also read back as a plain run (`(iter step s).run st h = some (p, h')`) for
any step.

`#guard` needs `DecidableEq` of the view's type, and instance search does not unfold `Pos B`
through the instance, so the checks go through `viewM`/`viewL`, which state the positions' type.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Machine.Bounded

open FVM

/-- `Except` has no `DecidableEq`: the checks compare through `Sum` (outcome left, value right). -/
def ofExcept {ε α : Type} : Except ε α → ε ⊕ α
  | .ok a => .inr a
  | .error e => .inl e

/-- A final result with its state, as `#guard` compares it. -/
def fin {α : Type} (p : Except String α × Nat) : (String ⊕ α) × Nat := (ofExcept p.1, p.2)

/-! ## The `Option` base -/

/-- `SemB` over `Option`: outcomes `String`, a step counter as state. -/
abbrev M := SemB String Nat Option

/-- The view of a run from state `s`, observed. -/
def viewM {α : Type} (x : M α) (s : Nat) : Option (((String ⊕ α) × Nat) × Unit) :=
  (view (x.run s) ()).map fun q => (fin q.1, q.2)

/-- Counts the step, throws at `bad`, exits at `n`. -/
def countStep (n bad : Nat) (i : Nat) : M (Nat ⊕ Nat) := do
  modify (· + 1)
  if i = bad then throw "ub"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

#guard viewM (iterFuel (countStep 10 2) 3 0) 0 = some ((.inl "ub", 3), ())
#guard viewM (iterFuel (countStep 10 2) 2 0) 0 = none
#guard viewM (iterFuel (countStep 3 100) 4 0) 5 = some ((.inr 3, 9), ())
#guard viewM (iterFuel (countStep 3 100) 3 0) 5 = none

example (k s st : Nat) :
    (iterFuel (countStep 3 100) k s).run st ⊑ (iter (countStep 3 100) s).run st :=
  SemB.run_iterFuel_le _ k s st

/-- Within three steps the unrolling reaches UB at `2`, with the counter at `3`: so does the
loop. -/
example : view ((iter (countStep 10 2) 0).run 0) () = some ((.error "ub", 3), ()) :=
  SemB.bounded_bug_real (k := 3) rfl

/-- Within four steps the unrolling leaves with `3`: so does the loop. -/
example : view ((iter (countStep 3 100) 0).run 5) () = some ((.ok 3, 9), ()) :=
  SemB.run_iter_of_iterFuel (k := 4) rfl

/-- Every terminated run of the unrolling with fuel 4 returns `3`, from any state. -/
theorem fuel_returns : ∀ st p (j : ResultView.Pos Option),
    view ((iterFuel (countStep 3 100) 4 0).run st) () = some (p, j) → p.1 = .ok 3 := by
  intro st p j h
  cases h
  rfl

/-- Hence so does every run of the loop that leaves within four steps. -/
example (st : Nat) :
    view ((iter (countStep 3 100) 0).run st) () = some ((.ok 3, st + 4), ()) ∧
      ((.ok 3, st + 4) : Except String Nat × Nat).1 = .ok 3 :=
  SemB.bounded_sound (Q := fun p _ => p.1 = .ok 3) fuel_returns rfl

/-- From `0` the loop takes four steps, three that go round and one that leaves, so the unrolling
with fuel 4 terminates from every state: it is the loop. -/
example : iter (countStep 3 100) 0 = iterFuel (countStep 3 100) 4 0 :=
  SemB.iter_eq_iterFuel_of_ret fun _ _ => Option.some_ne_none _

/-- The unwinding assertion on `Option`: a total triple of the unrolling with fuel 4 (exception
postcondition `ResultView.Logic.total Option = fun _ => False`: no run is `none`), by computing
the run from every state. -/
theorem fuel_total :
    Triple (iterFuel (countStep 3 100) 4 0 : M Nat) (fun _ => True) (fun r st => r = 3 ∧ 4 ≤ st)
      (fun _ _ => False, ResultView.Logic.total Option) :=
  ⟨fun st _ => ⟨rfl, Nat.le_add_left 4 st⟩⟩

/-- Hence the loop's triple, for any exception postcondition of the base. -/
example : Triple (iter (countStep 3 100) 0 : M Nat) (fun _ => True) (fun r st => r = 3 ∧ 4 ≤ st)
    (fun _ _ => False, fun _ => True) :=
  SemB.iter_of_iterFuel_total _ 4 0 _ _ _ _ fuel_total

/-- The same total triple by `vcgen` (docs: machine layer, "Bounded checks"): the out-of-fuel
`stuck` is shown unreachable through `SemB.stuck_spec_total`. -/
theorem fuel_total_vcgen :
    Triple (iterFuel (countStep 3 100) 4 0 : M Nat) (fun st => st = 0) (fun r st => r = 3 ∧ st = 4)
      (fun _ _ => False, ResultView.Logic.total Option) := by
  simp only [iterFuel, countStep]
  vcgen [kont]
  all_goals simp_all

example : Triple (iter (countStep 3 100) 0 : M Nat) (fun st => st = 0) (fun r st => r = 3 ∧ st = 4)
    (fun _ _ => False, fun _ => True) :=
  SemB.iter_of_iterFuel_total _ 4 0 _ _ _ _ fuel_total_vcgen

/-! ## The log base `LogBase Nat` -/

/-- `SemB` over the log base `LogBase Nat`: the event log is in the base's state. -/
abbrev L := SemB String Nat (LogBase Nat)

/-- The lifted view of a run from state `s` and log `h`, observed. -/
def viewL {α : Type} (x : L α) (s : Nat) (h : List Nat) :
    Option (((String ⊕ α) × Nat) × List Nat × Unit) :=
  (view (x.run s) (h, ())).map fun q => (fin q.1, q.2)

/-- `countStep`, logging the loop state on the base first. -/
def logStep (n bad : Nat) (i : Nat) : L (Nat ⊕ Nat) := do
  monadLift (modify (· ++ [i]) : LogBase Nat Unit)
  modify (· + 1)
  if i = bad then throw "ub"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

#guard viewL (iterFuel (logStep 10 2) 3 0) 0 [] = some ((.inl "ub", 3), [0, 1, 2], ())
#guard viewL (iterFuel (logStep 10 2) 2 0) 0 [] = none
#guard viewL (iterFuel (logStep 3 100) 4 0) 0 [9] = some ((.inr 3, 4), [9, 0, 1, 2, 3], ())

/-- The bounded bug, with its log, at the lifted view. -/
example : view ((iter (logStep 10 2) 0).run 0) (([] : List Nat), ()) =
    some ((.error "ub", 3), ([0, 1, 2], ())) :=
  SemB.bounded_bug_real (k := 3) rfl

example : view ((iter (logStep 3 100) 0).run 0) (([9] : List Nat), ()) =
    some ((.ok 3, 4), ([9, 0, 1, 2, 3], ())) :=
  SemB.run_iter_of_iterFuel (k := 4) rfl

/-- Terminated from every state and every log: the unrolling with fuel 4 is the loop. -/
example : iter (logStep 3 100) 0 = iterFuel (logStep 3 100) 4 0 :=
  SemB.iter_eq_iterFuel_of_ret fun _ _ => Option.some_ne_none _

/-- The unwinding assertion at this base, through the lifted logic: `vcgen` proves the total triple
of the unrolling with fuel 4 (the log ends with the states of the four steps), hence the loop's
triple. -/
theorem logFuel_total :
    Triple (iterFuel (logStep 3 100) 4 0 : L Nat) (fun st h => st = 0 ∧ h = [])
      (fun r st h => r = 3 ∧ st = 4 ∧ h = [0, 1, 2, 3])
      (fun _ _ _ => False, ResultView.Logic.total (LogBase Nat)) := by
  simp only [iterFuel, logStep]
  vcgen [kont]
  all_goals simp_all

example : Triple (iter (logStep 3 100) 0 : L Nat) (fun st h => st = 0 ∧ h = [])
    (fun r st h => r = 3 ∧ st = 4 ∧ h = [0, 1, 2, 3]) (fun _ _ _ => False, fun _ => True) :=
  SemB.iter_of_iterFuel_total _ 4 0 _ _ _ _ logFuel_total

/-- The generic check read back as a plain run of the base, for any step: a run of the unrolling
from state `st` and log `h` that ends is the loop's run. -/
example {ε σ E S R : Type} {step : S → SemB ε σ (LogBase E) (S ⊕ R)} {k : Nat}
    {s : S} {st : σ} {h : List E} {p : Except ε R × σ} {h' : List E}
    (hk : (iterFuel step k s).run st h = some (p, h')) : (iter step s).run st h = some (p, h') := by
  have hv : view ((iterFuel step k s).run st) (h, ()) = some (p, (h', ())) := by
    show Option.map _ (Option.map _ ((iterFuel step k s).run st h)) = _
    rw [hk]; rfl
  have := SemB.run_iter_of_iterFuel hv
  change Option.map _ (Option.map _ ((iter step s).run st h)) = _ at this
  revert this
  cases (iter step s).run st h with
  | none => intro h; cases h
  | some q => intro hq; cases hq; rfl

end FVM.Tests.Core.Machine.Bounded
