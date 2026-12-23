import Equiv.Whole.ArgvStrLowNewRestCallIntr
import Equiv.Whole.ArgvStrLowNewRestTerm

/-!
# The rest arm

`newLowRest : NewLowRestStmt` is `newLowRest_of_arms` (`ArgvStrLowNewRest`) applied to its two
seams:
* `sizeCallArm : SizeCallArmStmt` (`ArgvStrLowNewRestCallIntr`): the callee arm
  `sizeCallArm_of` with the intrinsic arm `sizeIntrArm`;
* `sizeTermArm : SizeTermArmStmt` (`ArgvStrLowNewRestTerm`).

It is a module of its own because the two arms import `ArgvStrLowNewRest`. Consumers
(`strLowStmt_of_rest newLowRest`) import this module.

Rule 6 is in the modules of the pieces: `ArgvStrLowNewRestExamples` (the composition, the init
class, and the `¬ Placing` mutation), `ArgvStrLowNewRestCallExamples`,
`ArgvStrLowNewRestCallIntrExamples` and `ArgvStrLowNewRestTermExamples` (one reached instance
and one mutation for each arm). This file adds no new definitions or theorems beyond the
composition.

Nothing is assumed: no `axiom`, no `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **The rest arm of F5 (c)**: in `StrCtx`, under `StrLockV`, a `machineT` step from a
configuration that is not `Placing` adds only blocks that end at or below `argvLow`. -/
theorem newLowRest : NewLowRestStmt := newLowRest_of_arms sizeCallArm sizeTermArm

end Equiv.Whole.ArgvStrEq
