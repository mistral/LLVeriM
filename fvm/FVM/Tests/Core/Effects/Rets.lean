import FVM.Core.Effects.Rets

/-!
# Tests for `FVM.Core.Effects.Rets`

What a computation returns, over the smallest state with counters (`Ticks`): a bound on the sum of
two capped choices, piece by piece (`Rets.bind`, `Rets.pure`), and a continuation that uses the
bound on what the first part returned (`Rets.bind_of`).
-/

namespace FVM.Tests.Core.Effects.Rets

open FVM

/-- The computations of the tests: no error, state `Ticks`, no event. -/
abbrev TM := SemM Unit Ticks Unit

/-- **What two choices return**: the sum of the answers, each capped at `7`, is at most `14`,
whatever the oracle. -/
example : Rets (fun v => v ≤ 2 * 7) (do
    let n ← (chooseInt : TM Nat)
    let m ← chooseEnv
    pure (min n 7 + min m 7)) :=
  Rets.bind fun _ => Rets.bind fun _ => Rets.pure (by omega)

/-- **`Rets.bind_of`**: the continuation uses what the first computation returns, an answer
capped at `7`, to bound its own. -/
example : Rets (fun v => v ≤ 14) (do
    let n ← (min · 7) <$> (chooseInt : TM Nat)
    pure (n + n)) :=
  Rets.bind_of (Q := fun n => n ≤ 7) (Rets.map fun a => Nat.min_le_right a 7)
    fun _ hn => Rets.pure (by omega)

end FVM.Tests.Core.Effects.Rets
