import Equiv.Whole.StartLinkCallInitFn
import Equiv.Whole.StartLinkCallBegin
import Equiv.Whole.StartLinkCallCode
import Equiv.Whole.StartLinkNoVaEnv

/-!
# `stepSim_stmt .call`: the closer

`stepSim_call` assembles the call class of the step
simulation from its arms through `StartLinkStepCall.stepSim_call_of_cases`:

* A2 `StartLinkCallInitFn.initFnArm : InitFnArm_stmt`;
* A3 `StartLinkCallBegin.beginCallArm_of : StartActNoVa_stmt → BeginCallArm_stmt`;
* A4a `StartLinkCallCode.callCodeReach : callCodeReach_stmt`;
* A1 (`.decl`/`.block`) is used inside `stepSim_call_of_cases` (StartLinkCallEnvFrame).

The tail-call hide in A3 needs the named reach fact `StartLinkHideFrame.StartActNoVa_stmt`.
It is discharged here by `StartLinkNoVa.startActNoVa`. So `stepSim_call` has
no argument and no premise beyond `stepSim_stmt .call`'s own binders. std-3, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.StartLinkRel

set_option autoImplicit false

namespace Equiv.Whole.StartLinkStepCall

/-- **`stepSim_stmt .call`** from A2, A3 (with `StartActNoVa_stmt` discharged by `startActNoVa`)
and A4a. -/
theorem stepSim_call : stepSim_stmt .call :=
  stepSim_call_of_cases StartLinkCallInitFn.initFnArm
    (StartLinkCallBegin.beginCallArm_of StartLinkNoVa.startActNoVa) StartLinkCallCode.callCodeReach

end Equiv.Whole.StartLinkStepCall
