import FVM.Core.Effects.TickReadWalk

/-!
# Tests for `FVM.Core.Effects.TickReadWalk`

`TickRead` of a toy definition by one walk of its body (`semwalk`), over a state with counters and
a number: every form the kit registers (`getThe`, a `modifyThe` that moves no counter, whose side
goals the discharger `Nat.le_refl` closes, `throwThe` under a handler, `liftExcept`, a loop over a
list and over a range, `mapM`, `emit`), and a user leaf registered as `TickRead leaf`, which closes
the walk's `TickReadAt leaf s` goals at any state since `TickRead` is reducible.
-/

namespace FVM.Tests.Core.Effects.TickReadWalk

open FVM

/-- A state with counters and a number the computations write. -/
structure St where
  /-- The counters. -/
  t : Ticks := {}
  /-- A number, outside the counters. -/
  n : Nat := 0

instance : HasTicks St where
  ticks s := s.t
  setTicks s t := { s with t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

/-- Computations with a boolean outcome, state `St` and number events. -/
abbrev KM := SemM Bool St Nat

/-- A leaf: one internal choice. -/
def leaf : KM Nat := chooseInt

/-- `leaf` reads at its counters, registered for the walks of the definitions that use it. -/
@[semwalk] theorem leaf_tickRead : TickRead leaf := fun s => TickReadAt.choose .int s

/-- Every form the walk's rules cover, and the leaf. -/
def prog (l : List Nat) (k : Nat) : KM Nat := do
  let s ← getThe St
  modifyThe St fun st => { st with n := st.n + 1 }
  let a ← tryCatch (throwThe Bool true) fun _ => leaf
  let b ← liftExcept (if s.n = 0 then .error false else .ok s.n)
  let mut acc := a + b
  for x in l do
    acc := acc + x
  for i in [0:k] do
    let c ← chooseEnv
    acc := acc + i + c
  let cs ← l.mapM fun _ => leaf
  SemM.emit acc
  pure (acc + cs.length)

/-- **`prog` reads at its counters**, by one walk from any state. -/
theorem prog_tickRead (l : List Nat) (k : Nat) : TickRead (prog l k) := by
  intro s; unfold prog; semwalk (disch := exact Nat.le_refl _)

end FVM.Tests.Core.Effects.TickReadWalk
