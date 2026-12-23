import Equiv.Whole.ArgvStrAvoidCall
import Equiv.Whole.ArgvStrAvoidTerm
import Equiv.Whole.ArgvStrAvoidStart
import Equiv.Whole.ArgvStrAvoidAlloc
import Equiv.Whole.ArgvStrAvoidResumeShape
import Equiv.Whole.ArgvStrAvoidStore
import Equiv.Whole.ArgvStrAvoidOpsCast
import Equiv.Whole.ArgvStrAvoidLoad
import Equiv.Whole.ArgvStrAvoidCallIntr

/-!
# The L-side half of the `argv` lock: the assembly

`strLinkL_of` (`ArgvStrAvoid`) with every case filled in:

| case | proof | file |
|---|---|---|
| `StartCase` | `startCase` | `ArgvStrAvoidStart` |
| `InitCase` | `initCase` | `ArgvStrAvoidCall` |
| `AllocaCase`, `EnvStepCase` | `allocaCase`, `envStepCase` | `ArgvStrAvoidAlloc` |
| `TermCase` | `termCase` | `ArgvStrAvoidTerm` |
| `StoreCase` | `storeCase` | `ArgvStrAvoidStore` |
| `CallCase` | `callCase` (`callCase_of intrOff`: callee arm, intrinsic arm) | `ArgvStrAvoidCallStep`, `ArgvStrAvoidCallIntr` |
| `LoadCase` | `loadCase` | `ArgvStrAvoidLoad` |
| `OpCase` | `opCase` | `ArgvStrAvoidOpsCases`, `ArgvStrAvoidOpsCast` |
| `EnvResumeCase` | `envResumeCase` | `ArgvStrAvoidCases` |
| `FnResumeCase` | `fnResumeCase_of resumeShape` | `ArgvStrAvoidResume`, `ArgvStrAvoidResumeShape` |

Every case is proved, so `strLinkL_of_open` takes only the inputs `StrLowStmt`
and `StrShapeStmt`, as `strLinkL_of` does. (The name is kept for its users; nothing in it is
open beyond those two inputs.)
-/

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **`CallCase`**: the callee arm (`callCase_of`) with the intrinsic arm `intrOff`. -/
theorem callCase : CallCase := callCase_of intrOff

/-- **`StrLinkLStmt` from the other rows' F5/F8 inputs**: every case of `strLinkL_of` is proved. -/
theorem strLinkL_of_open (hLow : StrLowStmt) (hSh : StrShapeStmt) : StrLinkLStmt :=
  strLinkL_of startCase initCase callCase allocaCase loadCase storeCase opCase termCase
    envStepCase (fnResumeCase_of resumeShape) envResumeCase hLow hSh

end Equiv.Whole.ArgvStrEq
