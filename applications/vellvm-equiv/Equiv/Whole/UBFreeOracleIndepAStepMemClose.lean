import Equiv.Whole.UBFreeOracleIndepAStepMemIntr
import Equiv.Whole.UBFreeOracleIndepAStepMemAddrs
import Equiv.Whole.UBFreeOracleIndepAStepMemArgv
import Equiv.Whole.UBFreeOracleIndepAReachClose
import Equiv.Whole.UBFreeOracleIndepAAuxGlob

/-!
# Oracle independence (A): `StepSimAOn .mem` from its open reach inputs

This file assembles the `.mem` piece of `StepSimAStmt` from what is proved:

* the three cases in hypothesis form: `loadCaseH` (`UBFreeOracleIndepAStepMemLoadCase`),
  `storeCaseH` and `intrCaseH`;
* the bundle `MemAccReach` through `memAccReach_of`, with
  * `ArgvStartStmt` by `argvStart` (`UBFreeOracleIndepAStepMemArgv`),
  * `WfReach` by `wfReach_of_aux` at `UBFreeOracleIndepAAux`'s `auxReach_stmt`, which `UBFreeOracleIndepAReachClose`'s
    `auxReach_of_glob` gives from `UBFreeOracleIndepAAuxGlob`'s `globStartCase` and `globStepCase_of`,
  * `AddrsReach` by `addrsReach`.

The inputs that stay open are premises:

* `GlobMemStep`, the one open input of `globStepCase_of`;
* `NoFragReach` (`.A.route.nofrag`, `noFragReach_of`);
* `EnvAvoidReach` (`UBFreeOracleIndepAEnvAvoidProof`, `envAvoidReach_of_fnStep`).

This file adds no statement. `StepSimAOn .mem` is `UBFreeOracleIndepAStepKind`'s, and every premise is
a `Prop` stated elsewhere.

Status: 0 sorry; `stepSimA_mem_of_reach` uses only `[propext, Classical.choice, Quot.sound]`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open Equiv.Whole.UBFreeOracleIndepAStepKind

set_option autoImplicit false

/-- **`StepSimAOn .mem` from the open reach inputs**: the three cases are proved, and the bundle
comes from `argvStart`, `UBFreeOracleIndepAAux` (through `UBFreeOracleIndepAAuxGlob` at `GlobMemStep`), `addrsReach`, and the
two reach invariants `NoFragReach` and `EnvAvoidReach`. -/
theorem stepSimA_mem_of_reach (hGM : UBFreeOracleIndepAAux.GlobMemStep) (hN : NoFragReach)
    (hE : EnvAvoidReach) : StepSimAOn .mem :=
  stepSimA_mem_of_casesH
    (memAccReach_of argvStart
      (wfReach_of_aux (UBFreeOracleIndepAReachClose.auxReach_of_glob
        UBFreeOracleIndepAAux.globStartCase (UBFreeOracleIndepAAux.globStepCase_of hGM)))
      hN addrsReach hE)
    loadCaseH storeCaseH intrCaseH

end Equiv.Whole.UBFreeOracleIndepAStepMem
