import Equiv.Whole.UBFreeOracleIndepAEnvAvoidStep
import Equiv.Whole.UBFreeOracleIndepAStepCallMemJ4

/-!
# Oracle independence (A): `EnvAvoidReach` and `EnvArgsReach`, proved

This file only
assembles: the six arms of `FnStepCase` are proved in `UBFreeOracleIndepAEnvAvoid` (call
`fnStepCallCase`, store `fnStepStoreCase`, other instruction `fnStepOpCase`) and in
`UBFreeOracleIndepAEnvAvoidStep` (load `fnStepLoadCase`, `alloca`
`fnStepAllocaCase`, terminator `fnStepTermCase`). `fnStepCase_of` reassembles `FnStepCase`, and
`envAvoidReach_of_fnStep` / `envArgsReach_of_fnStep` close the two statements, every other case of
the induction being proved in `UBFreeOracleIndepAEnvAvoid`. `envArgsAvoidReach` gives
`UBFreeOracleIndepAStepCallMemJ4`'s `EnvArgsAvoidReach` (`UBFreeOracleIndepAStepCallMemJ4`), whose text is
`EnvArgsReach`'s, for `UBFreeOracleIndepAFinal`.

No new statement; `EnvAvoidReach` is `UBFreeOracleIndepAStepMemAcc`'s and `EnvArgsReach`
is `UBFreeOracleIndepAEnvAvoid`'s, with their pairs there.

**Status: proofs**; all four use only `[propext, Classical.choice, Quot.sound]`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAEnvAvoid

open Equiv.Whole.UBFreeOracleIndepAStepMem (EnvAvoidReach)

/-- **`FnStepCase`** (proved): a defined function's frame step keeps `EnvAvoidAt`. -/
theorem fnStepCase : FnStepCase :=
  fnStepCase_of fnStepCallCase fnStepAllocaCase fnStepLoadCase fnStepStoreCase fnStepOpCase
    fnStepTermCase

/-- **`EnvAvoidReach`** (proved). -/
theorem envAvoidReach : EnvAvoidReach := envAvoidReach_of_fnStep fnStepCase

/-- **`EnvArgsReach`** (proved): a reached environment frame's arguments avoid `A`. -/
theorem envArgsReach : EnvArgsReach := envArgsReach_of_fnStep fnStepCase

/-- **`EnvArgsAvoidReach`** (proved): `UBFreeOracleIndepAStepCallMemJ4`'s name for `EnvArgsReach`. -/
theorem envArgsAvoidReach : UBFreeOracleIndepAStepCall.EnvArgsAvoidReach := envArgsReach

end Equiv.Whole.UBFreeOracleIndepAEnvAvoid
