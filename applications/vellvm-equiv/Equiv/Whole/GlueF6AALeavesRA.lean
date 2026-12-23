import Equiv.Whole.RelocLoggedF0
import Equiv.Whole.F6EntryF0

/-!
# The route's relocated set `RA`

The `AALeaves` field producers (`AALinksF0Load`, `AALinksF0Puts`, ...) can state their results at
`RA p` and be imported by `GlueF6AALeaves`, which folds them (no import cycle). The namespace is
`GlueF6AALeaves`'s.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6AALeaves

open Equiv.Fragment (InF6)
open Equiv.Whole.F6 (Reach6)

set_option autoImplicit false

/-- **The route's relocated set**: `relocR` at the chosen entry's table. -/
def RA (p : Equiv.Fragment.Prog) : N → Prop :=
  Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p)

/-- The two copies of the chosen entry's table agree: `F6EntryF0.F0` (the glue's) and
`RelocTestAA.F0` have the same body. Producers stated at `RelocTestAA.F0` meet `RA` through this. -/
theorem F0_eq (p : Equiv.Fragment.Prog) :
    Equiv.Whole.F6EntryF0.F0 p = Equiv.Whole.RelocTestAA.F0 p := rfl

/-- `RA` at `F0`. -/
theorem RA_eq (p : Equiv.Fragment.Prog) :
    RA p = Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.RelocTestAA.F0 p) := rfl

/-- Alias for branches based on this fold: `RelocMappedRun.relocLogged_F0`, the canonical name. -/
theorem relocLogged_RA {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    ∀ x, Reach6 p (Equiv.Whole.F6EntryF0.F0 p) x → Equiv.Whole.AARelocSink.RelocLogged (RA p) x :=
  Equiv.Whole.RelocMappedRun.relocLogged_F0 hp

end Equiv.Whole.GlueF6AALeaves
