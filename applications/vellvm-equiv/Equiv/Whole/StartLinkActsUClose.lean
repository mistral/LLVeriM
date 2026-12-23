import Equiv.Whole.StartLinkActsUInit
import Equiv.Whole.StartLinkActsUFnStep
import Equiv.Whole.StartLinkActsUFnResume
import Equiv.Whole.StartLinkActsUEnvResume
import Equiv.Whole.StartLinkActsUEnvRest
import Equiv.Whole.StartLinkStepCtl

/-!
# The start link: `activeActsU` and `stepSim_ctl`

This file closes `StartLinkStepCtl.ActsU_stmt` from `StartLinkActsU.activeActs_of_arms` and the
five proved `DepthInv` arms. It then closes `stepSim_stmt .ctl` with
`StartLinkStepCtl.stepSim_ctl_of_acts`.

The arms are:
- `InitArm`: `StartLinkActsUInit.initArm`;
- `FnStepArm`: `StartLinkActsUFnStep.fnStepArm`;
- `EnvStepArm`: `StartLinkActsU.envStepArm`;
- `FnResumeArm`: `StartLinkActsU.fnResumeArm`;
- `EnvResumeArm`: `StartLinkActsU.envResumeArm`.

None of them is a premise of a theorem in this file: `activeActsU` and `stepSim_ctl` have no
binders beyond `ActsU_stmt`'s and `stepSim_stmt`'s own. No `sorry`.
-/

namespace Equiv.Whole.StartLinkActsUClose

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.StartLinkActsU

/-- **`activeActsU`** (`StartLinkStepCtl.ActsU_stmt`, r3 n3420896): at a reached function frame
of the unlinked run there is an active function and an activation. -/
theorem activeActsU {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o) {fr : FnFrame} {st : List CallFrame}
    {s : St} (h : ReachL m f args o (.exec (.fn fr) st, s)) : s.active ≠ [] ∧ s.acts ≠ [] :=
  activeActs_of_arms StartLinkActsUInit.initArm StartLinkActsUFnStep.fnStepArm envStepArm
    fnResumeArm envResumeArm hC h

/-- `activeActsU` at exactly `ActsU_stmt`'s type. -/
theorem activeActsU_stmt : StartLinkStepCtl.ActsU_stmt :=
  fun _ _ _ _ _ _ _ hC h => activeActsU hC h

/-- **The shared depth lemma** (`lastNF` of `StartActPlain`), arm-free:
`DepthInv` and no exit handler at every reached unlinked configuration. -/
theorem depthReach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x) :
    DepthInv x ∧ x.2.atexit.handlers = [] :=
  depth_of_arms StartLinkActsUInit.initArm StartLinkActsUFnStep.fnStepArm envStepArm
    fnResumeArm envResumeArm hC hx

/-- **`stepSim_stmt .ctl`**, from `StartLinkStepCtl.stepSim_ctl_of_acts` and `activeActsU`. -/
theorem stepSim_ctl : StartLinkRel.stepSim_stmt .ctl :=
  StartLinkStepCtl.stepSim_ctl_of_acts activeActsU_stmt

end Equiv.Whole.StartLinkActsUClose
