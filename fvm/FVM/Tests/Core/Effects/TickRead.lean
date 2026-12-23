import FVM.Core.Effects.TickRead

/-!
# Tests for `FVM.Core.Effects.TickRead`

Over the smallest state with counters (`Ticks`): two choices, a loop of choices and a handled
error read their oracles at their counters, by the calculus (`TickRead.bind`, `TickRead.forIn`,
`TickReadAt.tryCatch`); a computation that reads its oracle itself at a position no counter
covers does not (`not_tickRead_peek`).
-/

namespace FVM.Tests.Core.Effects.TickRead

open FVM

/-- The computations of the tests: no error, state `Ticks`, no event. -/
abbrev TM := SemM Unit Ticks Unit

/-- An internal choice, then an environment answer: their sum. -/
def twoChoices : TM Nat := do
  let n ← chooseInt
  let m ← chooseEnv
  pure (n + m)

/-- **Two choices read at their counters.** -/
theorem twoChoices_tickRead : TickRead twoChoices :=
  fun s => (TickReadAt.choose .int s).bind fun _ _ _ s₁ _ =>
    (TickReadAt.choose .env s₁).bind fun _ _ _ _ _ => TickReadAt.pure _ _

-- At the zero oracles from zero counters: `0`, both counters at `1`.
#guard match (twoChoices.run Orc.zero {} : T Unit (Except Unit Nat × Ticks)) with
  | .ret _ (.ok v, t) => v == 0 && t == ⟨1, 1⟩
  | _ => false

/-- **A loop of choices reads at its counters**: one internal choice per element. -/
theorem loop_tickRead :
    TickRead (forIn [1, 2, 3] 0 fun a b => do
      let n ← (chooseInt : TM Nat)
      pure (ForInStep.yield (b + n + a))) :=
  TickRead.forIn (fun _ _ => TickRead.bind (fun s => TickReadAt.choose .int s)
    fun _ => TickRead.pure _) 0

/-- **A handled error reads at its counters**: the handler chooses again. -/
theorem handled_tickRead (s : Ticks) :
    TickReadAt (tryCatch (throw () : TM Nat) fun _ => chooseInt) s :=
  TickReadAt.tryCatch (TickReadAt.throw _ _) fun _ _ _ s₁ _ => TickReadAt.choose .int s₁

/-- A computation that reads its internal oracle at position `5` itself, moving no counter. -/
def peek : TM Nat := do return (← read).int 5

/-- **Reading the oracle itself is not reading at the counters**: from zero counters the window
is empty, yet the answer depends on the oracle. -/
theorem not_tickRead_peek : ¬ TickRead peek := by
  intro h
  have hr : peek.run Orc.zero {} = .ret [] (.ok 0, {}) := rfl
  have := (h {} Orc.zero [] (.ok 0) {} hr).2 ⟨fun _ => 1, fun _ => 0⟩ fun kd n _ hn => by
    cases kd <;> exact absurd hn (Nat.not_lt_zero n)
  have h1 : peek.run ⟨fun _ => 1, fun _ => 0⟩ {} = .ret [] (.ok 1, {}) := rfl
  rw [h1] at this
  simp at this

end FVM.Tests.Core.Effects.TickRead
