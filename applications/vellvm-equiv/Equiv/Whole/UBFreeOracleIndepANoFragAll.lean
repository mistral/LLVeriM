import Equiv.Whole.UBFreeOracleIndepANoFragResume
import Equiv.Whole.UBFreeOracleIndepANoFragIntr

/-!
# `NoFragReach` with every `UBFreeOracleIndepANoFrag` case discharged

`noFragReach_of` (UBFreeOracleIndepANoFragResume) with its
`NoFragIntrCase` premise filled by `noFragIntrCase` (UBFreeOracleIndepANoFragIntr). The
remaining premises are the reach invariants proved elsewhere on the route: `invOwn4_stmt`,
`auxReach_stmt` and `BeginCallOwnCase` (wired at AFinal), `EnvAvoidReach` and `AddrsReach`
(constraint: their proofs do not use `NoFragReach`). -/

namespace Equiv.Whole.UBFreeOracleIndepANoFragAll

open Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepANoFragResume

/-- **`NoFragReach`** from the route's reach invariants; no `UBFreeOracleIndepANoFrag` case is open. -/
theorem noFragReach_of_inv (hInv : invOwn4_stmt) (hAux : UBFreeOracleIndepAAux.auxReach_stmt)
    (hBC : UBFreeOracleIndepAFnStep.BeginCallOwnCase)
    (hEA : UBFreeOracleIndepAStepMem.EnvAvoidReach)
    (hAA : UBFreeOracleIndepAStepMem.AddrsReach) :
    UBFreeOracleIndepAStepMem.NoFragReach :=
  noFragReach_of hInv hAux hBC hEA hAA UBFreeOracleIndepANoFragIntr.noFragIntrCase

end Equiv.Whole.UBFreeOracleIndepANoFragAll
