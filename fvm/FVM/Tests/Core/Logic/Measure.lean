import FVM.Core.Logic.Measure

/-!
# Tests for `FVM.Core.Logic.Measure`

The lexicographic order on pairs of naturals, at concrete pairs: a smaller first component wins
whatever the second (`lexNat_left`), an equal first component defers to the second
(`lexNat_right`), and the arithmetic form (`lexNat_rel_iff`) refutes the pairs that are not below.
Its use as the measure of a total rule is in the tests of `FVM.Core.Logic.Floyd` (a two-phase
loop), `FVM.Core.Logic.Jumps` (a control-flow graph) and `FVM.Core.Logic.Calls` (Ackermann's
function).
-/

namespace FVM.Tests.Core.Logic.Measure

open FVM

/-- The first component decreases: the second may grow. -/
example : Measure.lexNat.rel (1, 9) (2, 0) := Measure.lexNat_left (by decide)

/-- The first component stays: the second decreases. -/
example : Measure.lexNat.rel (2, 0) (2, 1) := Measure.lexNat_right (by decide)

/-- Neither: a larger first component, or an equal pair. -/
example : ¬ Measure.lexNat.rel (2, 0) (1, 9) := by rw [Measure.lexNat_rel_iff]; omega
example : ¬ Measure.lexNat.rel (2, 1) (2, 1) := by rw [Measure.lexNat_rel_iff]; omega

/-- The arithmetic form closes a decrease with a variable, as the total rules' VCs need. -/
example (a b : Nat) : Measure.lexNat.rel (a, b) (a + 1, 0) := by
  rw [Measure.lexNat_rel_iff]; omega

end FVM.Tests.Core.Logic.Measure
