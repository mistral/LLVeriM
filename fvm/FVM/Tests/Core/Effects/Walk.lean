import FVM.Core.Effects.Walk

/-!
# Tests for `FVM.Core.Effects.Walk`

The walker proves no divergence of a small program from its registered leaves, one lemma per
definition. Two leaves have slow proofs (`burn` spends CPU time in each): registration reads only
their statements, so the third lemma, which uses both, is elaborated without waiting for either
proof, and the two proofs run in parallel (the module's user time exceeds its wall time).
-/

namespace FVM.Tests.Core.Effects.Walk

open FVM Lean Elab Tactic

/-- Spends CPU time in a proof: `n` rounds of a linear congruential generator. -/
elab "burn " n:num : tactic => do
  let mut x : UInt64 := 1
  for _ in [0:n.getNat] do
    x := x * 6364136223846793005 + 1442695040888963407
  if x == 0 then throwError "burn: zero"

/-- The computations of the tests: a boolean outcome, a counter as the state, no event. -/
abbrev WM := SemM Bool Nat Unit

/-- Read the counter and bump it. -/
def tick : WM Nat := do
  let n ← get
  set (n + 1)
  pure n

/-- Two ticks, their sum. -/
def twoTicks : WM Nat := do
  let a ← tick
  let b ← tick
  pure (a + b)

/-- A slow leaf: a tick whose lemma spends CPU time. -/
@[semwalk] theorem noDiv_tick (o : Orc) : SemM.NoDiv tick o := by
  burn 15000000
  unfold tick; semwalk

/-- A second slow leaf. -/
@[semwalk] theorem noDiv_twoTicks (o : Orc) : SemM.NoDiv twoTicks o := by
  burn 15000000
  unfold twoTicks; semwalk

/-- A definition that uses both leaves. -/
def program : WM Nat := do
  let a ← twoTicks
  let b ← tick
  if a < b then pure a else throw false

/-- **The walk from the leaves**: `bind`, the `if` and the two registered leaves. -/
theorem noDiv_program (o : Orc) : SemM.NoDiv program o := by
  unfold program; semwalk

/-- A hypothesis is a leaf: the walk closes the computation it cannot decompose by assumption. -/
example (x : WM Nat) (o : Orc) (h : SemM.NoDiv x o) : SemM.NoDiv (x >>= fun n => pure n) o := by
  semwalk

/-! ## A product of two properties, one guarded -/

/-- The outcome the product rules out: `true`. `program` throws only `false`. -/
abbrev IsTrue : Bool → Prop := (· = true)

/-- **Never diverges, and under `True` raises no `true`**: one walk of `program`, the product
split at its leaves. -/
abbrev Both' {α : Type} (x : WM α) (o : Orc) : Prop :=
  SemM.Both (fun _ y => SemM.NoDiv y o) (SemM.Guard True fun _ y => SemM.NoThrowAt IsTrue y o) α x

/-- `tick`'s product, its only lemma for the guarded component: the walk of `program` that follows
closes that component at `tick` only through this leaf, so it splits the product at the leaves. -/
@[semwalk] theorem both_tick (o : Orc) : Both' tick o := by
  unfold tick; semwalk (disch := decide)

/-- The guarded component holds of `program` because its `throw false` is not `true` (the
discharger's side goal `¬ IsTrue false`): a `NoThrowAt` or `Guard` rule that stopped applying
would leave it open. -/
theorem both_program (o : Orc) : Both' program o := by
  unfold program twoTicks; semwalk (disch := decide)

/-- The components are projections. -/
example (o : Orc) : SemM.NoDiv program o := (both_program o).1

/-- **A product the walk cannot close stays whole** (`semwalk_last`): `throw true` never diverges,
but its guarded component fails (`¬ IsTrue true` is false), so the split at this leaf is rolled back
and the goal left as it was, not as a closed `NoDiv` half beside an open one. -/
example (o : Orc) (h : False) : Both' (throw true : WM Nat) o := by
  semwalk (disch := decide)
  guard_target =ₛ Both' (throw true : WM Nat) o
  exact h.elim

/-- **`semwalk_last` keeps the other goals**: it closes the main goal and leaves the second one
open. -/
example (o : Orc) : Both' (pure 1 : WM Nat) o ∧ SemM.NoDiv (pure 2 : WM Nat) o := by
  refine ⟨?_, ?_⟩
  semwalk_last (disch := decide)
  guard_target =ₛ SemM.NoDiv (pure 2 : WM Nat) o
  semwalk

/-- A handler, a loop over a list and a lifted `Except` result. -/
def loop (l : List Nat) : WM Nat := do
  let mut acc := 0
  for n in l do
    let m ← liftExcept (if n = 0 then .error false else .ok n)
    acc := acc + m
  tryCatch (pure acc) fun _ => pure 0

theorem noDiv_loop (l : List Nat) (o : Orc) : SemM.NoDiv (loop l) o := by
  unfold loop; semwalk

end FVM.Tests.Core.Effects.Walk
