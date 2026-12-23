import Lean.Elab.Command

/-!
# Tests for `FVM.Core.Iteration.Combinators`: why the module exists

`partial_fixpoint` rejects a recursive call under `tryCatch` unless the monotonicity lemmas of
`FVM.Core.Iteration.Combinators` are registered. This module does not import them, so the definition
below fails, and `#guard_msgs` pins the error. If a Lean release proves the monotonicity itself,
this test fails, and `FVM.Core.Iteration.Combinators` can go.

The definition is elaborated inside `withoutModifyingEnv`: after the error, Lean would otherwise
add `catchDown` as an opaque constant that depends on `sorryAx`.
-/

open Lean.Order

namespace FVM.Tests.Core.Iteration.TryCatchRejected

/-- The toy monad built from transformers of `FVM.Tests.Core.Iteration.Combinators`; the bottom is
`none`. -/
abbrev M := ExceptT String (StateT (List Nat) Option)

set_option hygiene false in
open Lean Elab Command in
/--
error: Could not prove 'FVM.Tests.Core.Iteration.TryCatchRejected.catchDown' to be monotone in its
recursive calls:
  Cannot eliminate recursive call `catchDown (n - 1)` enclosed in
    tryCatch (catchDown (n - 1)) fun x => pure n
-/
#guard_msgs in
run_cmd withoutModifyingEnv <| elabCommand (← `(command|
  def catchDown (n : Nat) : M Nat := do
    if n = 0 then throw "bottom"
    tryCatch (catchDown (n - 1)) (fun _ => pure n)
  partial_fixpoint))

end FVM.Tests.Core.Iteration.TryCatchRejected
