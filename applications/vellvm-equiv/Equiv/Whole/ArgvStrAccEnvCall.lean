import Equiv.Whole.ArgvStrAccEnvSite
import Equiv.Whole.ArgvStrAccEnvArgs

/-!
# F3.env reduced to the call heads

`strAccEnv_of_call : StrAccEnvOfCallStmt` (`ArgvStrAccEnv`): F3 at external call heads
(`StrAccCall`) on every reached configuration of the `"todo"` run gives F3.env (`StrAccEnvStmt`).
It is the composition `strAccEnv_of_call_of` (`ArgvStrAccEnv`) applied to its two halves, both
proved:

* `envArgs_callSite : EnvArgsCallSiteStmt` (`ArgvStrAccEnvSite`): an acting
  `free`/`puts` environment frame was started by a reached call head whose `beginCall` handed it its
  arguments;
* `callArgKeep : CallArgKeepStmt` (`ArgvStrAccEnvArgs`): `beginCall` of a
  declared `free`/`puts` hands on a `FreeArgOk` first operand as a `FreeArgOk` argument.

Rule 6 for the two halves is elsewhere; this file adds no statement.

Nothing is assumed: no `axiom`, no `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **F3.env from F3 at the call heads** (proved): `strAccEnv_of_call_of` at `envArgs_callSite`
and `callArgKeep`. -/
theorem strAccEnv_of_call : StrAccEnvOfCallStmt :=
  strAccEnv_of_call_of envArgs_callSite callArgKeep

end Equiv.Whole.ArgvStrEq
