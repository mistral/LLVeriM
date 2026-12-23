import FVM.Libraries.Memory.Binding.ArbMoves
import FVM.Tests.Concurrency.Pool.LetterFirst

/-!
# Tests of `FVM.Libraries.Memory.Binding.ArbMoves`

On the programs of `FVM.Tests.Concurrency.Pool.LetterFirst`. `selfJ`: the main thread joins itself,
a bad join (UB), which emits its event and leaves the thread where it was; under the model that
accepts a run with the event twice (`twice`), arbitrary continuation reports UB (`selfJ_arb`) and
letter-first does not (`selfJ_not_letterFirst`), so every run that witnesses `selfJ_arb` makes a
move after the fault (`arb_extra_needs_move`), and arbitrary continuation with no arbitrary move,
which is letter-first (`noArbMoveUB_iff`), reports nothing. `wprog`: letter-first keeps the faulting
operation's write and reports nothing (`wprog_not_letterFirst`), and neither does arbitrary
continuation with no arbitrary move.
-/

open FVM.Memory.Binding

namespace FVM.Tests.Memory.Binding.ArbMoves

open FVM.Tests.Concurrency.Pool.LetterFirst

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Concurrency.Pool.Toy

/-- Every run that witnesses `selfJ_arb` makes a move after the fault (`arb_extra_needs_move`). -/
example {L : List (Ev Nat Unit)} {A : List (Tid × Fault TErr)} {n : Nat}
    (hr : ArbRunN prog (orc []) selfJ L A n) (hi : (.root, .join .root .self) ∈ A)
    (hm : twice (.fin L)) :
    0 < n :=
  arb_extra_needs_move selfJ_not_letterFirst rfl hr hi hm

/-- **Arbitrary continuation with no arbitrary move is letter-first** (`noArbMoveUB_iff`), on
`selfJ` under `twice`: no report. -/
example : ¬ NoArbMoveUB (ε := TErr) twice prog (orc []) selfJ :=
  fun h => selfJ_not_letterFirst (noArbMoveUB_iff.mp h)

/-- Arbitrary continuation with no arbitrary move keeps the write, and reports nothing. -/
example : ¬ NoArbMoveUB noW wprog wpo wk₀ := fun h => wprog_not_letterFirst (noArbMoveUB_iff.mp h)

end FVM.Tests.Memory.Binding.ArbMoves
