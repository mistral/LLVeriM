import FVM.Core.Iteration.Combinators

/-!
# Tests for `FVM.Core.Iteration.Combinators`

`partial_fixpoint` accepts a recursive call under `tryCatch` (fixed handler) at a toy transformer
stack with events, `ExceptT String (StateT (List Nat) Option)`, and at the flat base
`ExceptT String Option`; the definitions execute. The trace base `T` (`FVM.Core.Trace`) lives in a
higher layer, so these tests do not use it.
-/

open Lean.Order

namespace FVM.Tests.Core.Iteration.Combinators

open FVM

/-- A toy monad built from transformers, with exceptions and an event log in the state; the bottom
is `none`. -/
abbrev M := ExceptT String (StateT (List Nat) Option)

/-- Appends an event to the log. -/
def emit (n : Nat) : M Unit := modify (· ++ [n])

/-- Counts down, emitting each `n`; at `0` it throws, and every level catches its callee's
exception, so only the innermost handler runs. -/
def catchDown (n : Nat) : M Nat := do
  if n = 0 then throw "bottom"
  emit n
  tryCatch (catchDown (n - 1)) (fun _ => pure n)
partial_fixpoint

/-- The same with `try … catch` syntax and the handler using the error. -/
def catchLen (n : Nat) : M Nat := do
  if n = 0 then throw "abc"
  try catchLen (n - 1) catch e => pure e.length
partial_fixpoint

/-- What a test observes of a terminated run: the events and the result. -/
def observe {α : Type} (x : M α) : Option (List Nat × Except String α) :=
  (x.run.run []).map fun (r, l) => (l, r)

#guard (observe (catchDown 3)).map (fun (l, r) => (l, r.toOption)) == some ([3, 2, 1], some 1)
#guard (observe (catchLen 5)).map (fun (l, r) => (l, r.toOption)) == some ([], some 3)
#guard (observe (catchDown 0)).map (fun (l, r) => (l, r.toOption)) == some ([], none)

/-- Over the flat base: `ExceptT String Option`. -/
def catchO (n : Nat) : ExceptT String Option Nat := do
  if n = 0 then throw "x"
  tryCatch (catchO (n - 1)) (fun _ => pure (n + 100))
partial_fixpoint

#guard ((catchO 2).run.map Except.toOption) == some (some 101)

/-- The fixpoint induction principle exists, so catching definitions are provable by it. -/
example : True := by
  have := @catchDown.fixpoint_induct
  trivial

end FVM.Tests.Core.Iteration.Combinators
