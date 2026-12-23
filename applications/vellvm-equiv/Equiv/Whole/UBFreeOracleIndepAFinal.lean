import Equiv.Whole.UBFreeOracleIndepAComposeProof
import Equiv.Whole.UBFreeOracleIndepAStepTriv
import Equiv.Whole.UBFreeOracleIndepAReachClose
import Equiv.Whole.UBFreeOracleIndepABeginCall
import Equiv.Whole.UBFreeOracleIndepAStepAlloc
import Equiv.Whole.UBFreeOracleIndepAStepOpsInst
import Equiv.Whole.UBFreeOracleIndepAStepCall
import Equiv.Whole.UBFreeOracleIndepAAuxGlob
import Equiv.Whole.UBFreeOracleIndepAFnStepRet
import Equiv.Whole.UBFreeOracleIndepAStepMemClose
import Equiv.Whole.UBFreeOracleIndepANoFragAll
import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
import Equiv.Whole.UBFreeOracleIndepAStepCallMemJ4
import Equiv.Whole.UBFreeOracleIndepAEnvAvoidProof

/-!
# Oracle independence: the top-level assembly with every proved piece filled

This file puts the pieces together into `UBFreeOracleIndep.ubfreeL_of_zero_stmt`, and keeps as
hypotheses only the named cases that are still open:

| piece | discharged by | open hypothesis left |
|---|---|---|
| `invOwn4_stmt` | `invOwn4_of_glob`, with `beginCallOwnCase_of` (from `auxReach_of_glob`) and `RetOwnCase` by `retOwnCase_of` at `placedReach_of` at `frameSteps_setting` | `GlobMemStep` (`GlobStartCase` is `globStartCase`, `GlobStepCase` its `globStepCase_of`) |
| `StepSimAStmt` | `stepSimA_of_kinds`, with `stepSimA_triv` for `.triv`, `stepSimA_ops` for `.ops`, `stepSimA_alloc_of_rootOff` for `.alloc` and `stepSimA_call_of_memJ4` for `.call` | `FreeArgOff0Stmt`. `StepSimAOn .mem` is `stepSimA_mem_of_reach`, its `NoFragReach` is `noFragReach_of_inv`, and `EnvAvoidReach` is `envAvoidReach`; `EnvMemJ4Stmt` is `envMemJ4_of` at `envArgsAvoidReach` |
| `RunMAStmt` → `ubfreeL_of_zero_stmt` | `ubfreeL_of_zero_of_parts` (`runMA_of_parts`, then `ubfreeL_of_zero_of`) | none |

* `stepSimA_of_open`: `StepSimAStmt` from `StepSimAOn .mem`, `FreeArgOff0Stmt` and `EnvMemJ4Stmt`;
* `invOwn4_of_open3`: `invOwn4_stmt` from `RetOwnCase` and `GlobMemStep`;
* `ubfreeL_of_zero_of_open`: `ubfreeL_of_zero_stmt` from the two open hypotheses above
  (`GlobMemStep`, `FreeArgOff0Stmt`).

When a hypothesis is proved, its argument is filled here. This file defines no case and restates
no statement. No `sorry`; standard axioms only.
-/

namespace Equiv.Whole.UBFreeOracleIndepAFinal
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepACompose
open Equiv.Whole.UBFreeOracleIndepAStepKind

/-- **`StepSimAStmt` with `.triv`, `.ops`, `.alloc` and `.call` filled**: from the open step kind
`.mem`, `UBFreeOracleIndepARootOff`'s `FreeArgOff0Stmt` (the one open input of `UBFreeOracleIndepAStepAlloc`) and `EnvMemJ4Stmt`
(the one open input of `UBFreeOracleIndepAStepCall`). -/
theorem stepSimA_of_open (hM : StepSimAOn .mem)
    (hF : UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt)
    (hJ : UBFreeOracleIndepAStepCall.EnvMemJ4Stmt) : StepSimAStmt :=
  stepSimA_of_kinds UBFreeOracleIndepAStepOpsInst.stepSimA_ops hM
    (UBFreeOracleIndepAStepAlloc.stepSimA_alloc_of_rootOff hF)
    (UBFreeOracleIndepAStepCall.stepSimA_call_of_memJ4 hJ)
    UBFreeOracleIndepAStepTriv.stepSimA_triv

/-- **`invOwn4_stmt` with `UBFreeOracleIndepABeginCall` filled**: `BeginCallOwnCase` is
`beginCallOwnCase_of` at `UBFreeOracleIndepAAux`'s `auxReach_stmt`, itself from the two `GlobOk` cases:
`UBFreeOracleIndepAAuxGlob`'s `globStartCase`, and `globStepCase_of` from the one open memory fact `GlobMemStep`. -/
theorem invOwn4_of_open3 (hR : UBFreeOracleIndepAFnStep.RetOwnCase)
    (hGM : UBFreeOracleIndepAAux.GlobMemStep) : invOwn4_stmt :=
  have hGS := UBFreeOracleIndepAAux.globStartCase
  have hGT := UBFreeOracleIndepAAux.globStepCase_of hGM
  UBFreeOracleIndepAReachClose.invOwn4_of_glob
    (UBFreeOracleIndepABeginCall.beginCallOwnCase_of
      (UBFreeOracleIndepAReachClose.auxReach_of_glob hGS hGT)) hR hGS hGT

/-- **(A), assembled**: `ubfreeL_of_zero_stmt` from the open named cases of `invOwn4_stmt`
(`UBFreeOracleIndepAAuxGlob`'s `GlobMemStep`; `RetOwnCase` is `UBFreeOracleIndepAFnStepRet`'s `retOwnCase_of` at `UBFreeOracleIndepAFnStepRetPlaced`'s
`placedReach_of` at `UBFreeOracleIndepAFnStepRetEnv`'s proved `frameSteps_setting`) and of
`StepSimAStmt` (`FreeArgOff0Stmt`; `EnvMemJ4Stmt` is `UBFreeOracleIndepAStepCallMemJ4`'s `envMemJ4_of` at
`argvStart`, `wfReach_of_aux`, `NoFragReach` and `UBFreeOracleIndepAEnvAvoidProof`'s `envArgsAvoidReach`), with
`StepSimAOn .mem` filled by `UBFreeOracleIndepAStepMemClose`'s `stepSimA_mem_of_reach` at `NoFragReach` (`UBFreeOracleIndepANoFrag`'s
`noFragReach_of_inv`, from `invOwn4_stmt`, `auxReach_stmt`, `beginCallOwnCase_of`, `addrsReach` and
`EnvAvoidReach`) and `UBFreeOracleIndepAEnvAvoidProof`'s proved `envAvoidReach`. -/
theorem ubfreeL_of_zero_of_open (hGM : UBFreeOracleIndepAAux.GlobMemStep)
    (hF : UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt) :
    UBFreeOracleIndep.ubfreeL_of_zero_stmt :=
  have hE := UBFreeOracleIndepAEnvAvoid.envAvoidReach
  have hEA := UBFreeOracleIndepAEnvAvoid.envArgsAvoidReach
  have hAux := UBFreeOracleIndepAReachClose.auxReach_of_glob UBFreeOracleIndepAAux.globStartCase
    (UBFreeOracleIndepAAux.globStepCase_of hGM)
  have hInv := invOwn4_of_open3
    (UBFreeOracleIndepAFnStepRet.retOwnCase_of (UBFreeOracleIndepAFnStepRetPlaced.placedReach_of
      UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting)) hGM
  have hN := UBFreeOracleIndepANoFragAll.noFragReach_of_inv hInv hAux
    (UBFreeOracleIndepABeginCall.beginCallOwnCase_of hAux) hE UBFreeOracleIndepAStepMem.addrsReach
  UBFreeOracleIndepAComposeProof.ubfreeL_of_zero_of_parts hInv
    (stepSimA_of_open (UBFreeOracleIndepAStepMem.stepSimA_mem_of_reach hGM hN hE) hF
      (UBFreeOracleIndepAStepCall.envMemJ4_of UBFreeOracleIndepAStepMem.argvStart
        (UBFreeOracleIndepAStepMem.wfReach_of_aux hAux) hN hEA))

end Equiv.Whole.UBFreeOracleIndepAFinal
