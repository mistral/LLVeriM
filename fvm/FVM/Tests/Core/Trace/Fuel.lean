import FVM.Core.Trace.Fuel
import FVM.Core.Trace.Stack

/-!
# Tests for `FVM.Core.Trace.Fuel`

`iterFuel` runs (and reduces by `rfl`) at the trace base `T` and at the monad `SemT` over it,
with `Nat` events. Out of fuel, the result is the `div` of the events emitted so far: it keeps
them, where the monad built from transformers over the log base in `FVM.Tests.Core.Iteration.Fuel`
loses them.
With enough fuel it is the loop's result, and a halted run found with fuel is the loop's run,
since `ret` is maximal in `T`. Out of fuel, a `wp` at `SemT` reads only the divergence
postcondition.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Trace.Fuel

open FVM

/-- The events at indices `0` to `n - 1` of a stream: a window that `#guard` can compare. -/
def window {E : Type} (s : Str E) (n : Nat) : List (Option E) := (List.range n).map s

/-! ## At `T` -/

/-- `for (i = 0; ; i++) { call @tick(i); if (i >= n) return i }`: emits `i` at each round. -/
def countStep (n : Nat) (i : Nat) : T Nat (Nat ⊕ Nat) :=
  T.ret [i] (if i < n then .inl (i + 1) else .inr i)

/-- `L0: br L0`: a silent spin. -/
def spinStep (i : Nat) : T Nat (Nat ⊕ Nat) := pure (.inl (i + 1))

/-- `L0: call @tick(i); i++; br L0`: a server, which emits at every round and never returns. -/
def serverStep (i : Nat) : T Nat (Nat ⊕ Nat) := T.ret [i] (.inl (i + 1))

-- with enough fuel: the trace and the result
#guard (iterFuel (countStep 3) 4 0).toOption == some ([0, 1, 2, 3], 3)
#guard (iterFuel (countStep 3) 100 0).toOption == some ([0, 1, 2, 3], 3)
-- out of fuel: no result, and the stream holds the events so far, then nothing
#guard (iterFuel (countStep 3) 3 0).toOption == none
#guard window (iterFuel (countStep 3) 3 0).events 5 == [some 0, some 1, some 2, none, none]
#guard window (iterFuel (countStep 3) 0 0).events 2 == [none, none]
-- a silent spin: no event, whatever the fuel
#guard window (iterFuel spinStep 100 0).events 3 == [none, none, none]
-- a server: one event per unit of fuel
#guard window (iterFuel serverStep 3 0).events 5 == [some 0, some 1, some 2, none, none]

/-- The bottom of `T` is `div Str.empty`, a divergence with no event, which `Stuck` computes. -/
example : (stuck : T Nat Nat) = .div Str.empty := rfl
example : (stuck : T Nat Nat) = Lean.Order.bot := stuck_eq_bot

/-- Out of fuel is `div` of the events so far, in the kernel. -/
example : iterFuel (countStep 3) 3 0 = .div (Str.ofList [0, 1, 2]) := rfl
example : iterFuel serverStep 2 0 = (.div (Str.ofList [0, 1]) : T Nat Nat) := rfl
example : iterFuel spinStep 5 0 = (.div Str.empty : T Nat Nat) := rfl
example : iterFuel (countStep 3) 4 0 = .ret [0, 1, 2, 3] 3 := rfl

/-- A halted run found with fuel is the loop's run: `ret` is maximal. -/
example : iter (countStep 3) 0 = .ret [0, 1, 2, 3] 3 :=
  iter_eq_iterFuel_of_maximal (countStep 3) 4 0
    (fun _ h => T.eq_of_ret_le (l := [0, 1, 2, 3]) (a := 3) h)

/-- The events of a run out of fuel are a prefix of the loop's trace (`iterFuel_le_iter`). -/
example : Str.ofList [0, 1, 2] ⊑ (iter serverStep 0).events :=
  T.div_le_iff.mp (iterFuel_le_iter serverStep 3 0)

/-- More fuel extends the trace (`iterFuel_mono`). -/
example : Str.ofList [0, 1] ⊑ Str.ofList [0, 1, 2] :=
  T.div_le_div.mp (iterFuel_mono serverStep (k := 2) (k' := 3) (by decide) 0)

/-! ## At the monad `SemT` over `T` -/

/-- The monad `SemT` with string errors, a round counter in the state and `Nat` events. -/
abbrev M := SemT String Nat Nat

/-- Emits `i`, counts the round in the state, fails at `i = bad`, returns once `i ≥ n`. -/
def stackStep (n bad : Nat) (i : Nat) : M (Nat ⊕ Nat) := do
  SemT.emit i
  modify (· + 1)
  if i = bad then throw "bad"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

/-- What a test observes of a halted run: the events, the outcome and the final state. -/
def observe {α : Type} (x : M α) (s : Nat) : Option (List Nat × (String ⊕ α) × Nat) :=
  (x.run s).toOption.map fun (l, r, s') =>
    (l, (match r with | .ok a => .inr a | .error e => .inl e), s')

#guard observe (iterFuel (stackStep 3 99) 4 0) 0 == some ([0, 1, 2, 3], .inr 3, 4)
#guard observe (iterFuel (stackStep 3 1) 10 0) 0 == some ([0, 1], .inl "bad", 2)
-- out of fuel: no outcome and no state, but the events so far
#guard observe (iterFuel (stackStep 3 99) 3 0) 0 == none
#guard window ((iterFuel (stackStep 3 99) 3 0).run 0).events 4 == [some 0, some 1, some 2, none]

example : (iterFuel (stackStep 3 99) 3 0).run 0 = .div (Str.ofList [0, 1, 2]) := rfl
example : (iterFuel (stackStep 3 1) 10 0).run 0 = .ret [0, 1] (.error "bad", 2) := rfl

/-- Out of fuel, a `wp` reads only the divergence postcondition, on the history followed by the
events so far. -/
example (post : Nat → Nat → List Nat → Prop) (EU : String → Nat → List Nat → Prop)
    (D : DivPost Nat) (h : List Nat) :
    wp (iterFuel (stackStep 3 99) 3 0) post (EU, D) 0 h =
      D (Str.prepend h (Str.ofList [0, 1, 2])) := by
  rw [SemT.wp_eq]; rfl

end FVM.Tests.Core.Trace.Fuel
