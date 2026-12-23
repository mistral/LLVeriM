import FVM.Core.Iteration.Fuel

/-!
# Tests for `FVM.Core.Iteration.Fuel`

`iterFuel` runs (and reduces by `decide`) at `Option` and at a toy monad built from transformers,
with events, `ExceptT String (StateT (List Nat) Option)`: out of fuel is the bottom (`none`, which
loses the events so far), with enough fuel it is the loop's result. At the trace base, where out of
fuel keeps the events so far, `FVM.Tests.Core.Trace.Fuel` tests the same.
-/

open Lean.Order

namespace FVM.Tests.Core.Iteration.Fuel

open FVM

/-- A toy monad built from transformers, with exceptions and an event log in the state; the bottom
is `none`. -/
abbrev M := ExceptT String (StateT (List Nat) Option)

/-- Appends an event to the log. -/
def emit (n : Nat) : M Unit := modify (· ++ [n])

/-- `for (i = 0; i < n; i++) acc += i; return acc` -/
def sumStep (n : Nat) : Nat × Nat → Option ((Nat × Nat) ⊕ Nat)
  | (i, acc) => if i < n then some (.inl (i + 1, acc + i)) else some (.inr acc)

def spin : Nat → Option (Nat ⊕ Nat) := fun i => some (.inl (i + 1))

-- out of fuel is divergence (`none`), not an error
#guard iterFuel (sumStep 5) 5 (0, 0) == none
-- six steps: five go round, the sixth leaves
#guard iterFuel (sumStep 5) 6 (0, 0) == some 10
#guard iterFuel (sumStep 5) 100 (0, 0) == some 10
#guard iterFuel spin 100 0 == none
#guard iter (sumStep 5) (0, 0) == some 10

/-- `iterFuel` reduces in the kernel, unlike `iter`. -/
example : iterFuel (sumStep 3) 4 (0, 0) = some 3 := by decide

/-- A result found with fuel is the loop's result. -/
example : iter (sumStep 3) (0, 0) = some 3 := iter_eq_some_of_iterFuel (k := 4) (by decide)

/-- Adequacy: the loop's result is reached with finite fuel. -/
example (n : Nat) (r : Nat) (h : iter (sumStep n) (0, 0) = some r) :
    ∃ k, iterFuel (sumStep n) k (0, 0) = some r := (iter_eq_some_iff _ _ _).mp h

example (step : Nat → Option (Nat ⊕ Nat)) (k : Nat) : iterFuel step k ⊑ iter step :=
  iterFuel_le_iter step k
example (step : Nat → M (Nat ⊕ Nat)) (k : Nat) : iterFuel step k ⊑ iter step :=
  iterFuel_le_iter step k
example (step : Nat → M (Nat ⊕ Nat)) (s : Nat) : iterFuel step 3 s ⊑ iterFuel step 7 s :=
  iterFuel_mono step (by decide) s
example : (stuck : M Nat) = Lean.Order.bot := stuck_eq_bot

/-! ## At the toy monad: out of fuel is `none`, the events so far are lost -/

/-- What a test observes of a terminated run: the events and the result. -/
def observe {α : Type} (x : M α) : Option (List Nat × Option α) :=
  (x.run.run []).map fun (r, l) => (l, r.toOption)

def countStep (n : Nat) (i : Nat) : M (Nat ⊕ Nat) := do
  emit i
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

#guard observe (iterFuel (countStep 3) 4 0) == some ([0, 1, 2, 3], some 3)
#guard observe (iterFuel (countStep 3) 3 0) == none
#guard observe (iterFuel (countStep 3) 2 0) == none
#guard observe (iter (countStep 3) 0) == some ([0, 1, 2, 3], some 3)

end FVM.Tests.Core.Iteration.Fuel
