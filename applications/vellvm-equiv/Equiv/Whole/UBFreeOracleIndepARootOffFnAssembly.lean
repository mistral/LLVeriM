import Equiv.Whole.UBFreeOracleIndepARootOffFnCall
import Equiv.Whole.UBFreeOracleIndepARootOffFnInst
import Equiv.Whole.UBFreeOracleIndepARootOffFnJump

/-!
# Assembly

`FnStepCase0` (the last case of `UBFreeOracleIndepARootOff.rootOff0_of_reach`) from the dispatcher
`fnStepCase0_of_arms3` (alloca, ret, ret void and unreachable proved there; `PlacedReachStmt`
discharged by `placedReach`) and the three arms:

* `callArm0 : CallArm0` (`UBFreeOracleIndepARootOffFnCall`),
* `instArm0 : InstArm0` (`UBFreeOracleIndepARootOffFnInst`),
* `jumpArm0 : JumpArm0` (`UBFreeOracleIndepARootOffFnJump`).

Consumers: `rootOff0 : rootOff0_stmt` and `freeArgOff0 : FreeArgOff0Stmt`. `FreeArgOff0Stmt` is
`UBFreeOracleIndepAStepAlloc`'s constant (`RootOff` exports it), the type that
`stepSimA_alloc_of_rootOff` and `UBFreeOracleIndepAFinal.stepSimA_of_open` take. Rule-6 instances of
each arm: `UBFreeOracleIndepARootOffFnExamples`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnAssembly

open Equiv.Whole.UBFreeOracleIndepARootOff Equiv.Whole.UBFreeOracleIndepARootOffFn

/-- **`FnStepCase0`**, unconditional. -/
theorem fnStepCase0 : FnStepCase0 :=
  fnStepCase0_of_arms3 UBFreeOracleIndepARootOffFnCall.callArm0
    UBFreeOracleIndepARootOffFnInst.instArm0 UBFreeOracleIndepARootOffFnJump.jumpArm0

/-- **`rootOff0_stmt`**, unconditional: the six cases of `rootOff0_of_reach`, all proved. -/
theorem rootOff0 : rootOff0_stmt :=
  rootOff0_of_arms3 UBFreeOracleIndepARootOffFnCall.callArm0
    UBFreeOracleIndepARootOffFnInst.instArm0 UBFreeOracleIndepARootOffFnJump.jumpArm0

/-- **`FreeArgOff0Stmt`**, unconditional. -/
theorem freeArgOff0 : FreeArgOff0Stmt :=
  freeArgOff0_of_arms3 UBFreeOracleIndepARootOffFnCall.callArm0
    UBFreeOracleIndepARootOffFnInst.instArm0 UBFreeOracleIndepARootOffFnJump.jumpArm0

/-- The same, named at `UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt` (the one constant). -/
theorem freeArgOff0_stepAlloc' : UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt := freeArgOff0

end Equiv.Whole.UBFreeOracleIndepARootOffFnAssembly
