import FVM.Core.Choice.RelocWalk

/-!
# Tests for `FVM.Core.Choice.RelocWalk`

`Reloc` of a toy definition by one walk of its body (`semwalk`), from the registered rules: an
internal choice, an `emit`, a loop of environment answers, a lifted result, a `get` whose
continuation reads only the environment counter (`reloc_get_bind`, its side goal closed by `rfl`)
and a `modify` of that counter, which commutes with relocating the internal one (`reloc_modify`).
A language's own `Reloc` leaf is registered on top and closes its calls.
-/

namespace FVM.Tests.Core.Choice.RelocWalk

open FVM FVM.SemM

/-- Computations with a boolean outcome, the counters as the state and number events. -/
abbrev RM := SemM Bool Ticks Nat

/-- An internal choice, emitted. -/
def leaf : RM Nat := do
  let n ← chooseInt
  SemM.emit n
  pure n

/-- `leaf` relocates, registered for the walks of the definitions that use it. -/
@[semwalk] theorem reloc_leaf : Reloc leaf := by
  unfold leaf; semwalk

/-- Two leaves, a loop of environment answers, a lifted result, a read of the environment counter
and a bump of it. -/
def prog (l : List Nat) : RM Nat := do
  let a ← leaf
  let mut acc := a
  for x in l do
    let m ← chooseEnv
    acc := acc + m + x
  let r ← liftExcept (if acc = 0 then .error false else .ok acc)
  let s ← get
  modify fun t : Ticks => { t with env := t.env + 1 }
  let b ← leaf
  pure (r + s.env + b)

/-- **`prog` relocates**, by one walk: the side goals (the `get`'s continuation ignores the internal
counter, the `modify` commutes with it) are closed by `rfl`. -/
theorem reloc_prog (l : List Nat) : Reloc (prog l) := by
  unfold prog; semwalk (disch := rfl)

end FVM.Tests.Core.Choice.RelocWalk
