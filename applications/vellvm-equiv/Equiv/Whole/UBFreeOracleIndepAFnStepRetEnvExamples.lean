import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
import Equiv.Whole.UBFreeOracleIndepAAuxGlobExamples
import Equiv.Whole.UBFreeVCNoHandlers

/-!
# Rule 6

* **Instance.** `frameSteps_global`: `frameSteps_setting` (`FrameStepsW`) applies at
  `docs/hypotheses/f4-examples/putsglobal.ll` (`globalM`, a module of the setting by
  `inSetting_global`, at the zero oracle). `declsBuiltin_global` is its `DeclsBuiltin` premise
  (`puts` only), derived by `declsBuiltin_of_setting`.
* **Mutation.** `not_declsBuiltin_ax`: `docs/hypotheses/ubfree/atexit_handler.ll` declares
  `__cxa_atexit`, which is not a built-in, so `envStepOk_builtin`'s premise fails there. An env
  frame for it takes the C++-runtime branch `Eh.exec` (`Eh.Fn.ofDecl?` maps `__cxa_atexit` to
  `.atexit`), whose vendored leaf `EhExecOk` is proved in LLVM2Lean; it does not reach
  `EnvFrame.step`.
  The module is outside F4 for the same reason: `not_inSetting_ax` (`declsBuiltin_of_setting`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAFnStepRetEnvExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
open Equiv.Whole.PutsF4Examples (globalM)

/-- Instance: `putsglobal.ll` declares built-ins only. -/
theorem declsBuiltin_global : Equiv.Corr.DeclsBuiltin globalM :=
  declsBuiltin_of_setting
    (UBFreeOracleIndepAAuxGlobExamples.inSetting_global _ (libOk_zero globalM "todo"))

/-- Instance: the frame steps (`FrameStepsW`, ok results only) hold at `putsglobal.ll`, as the main
thread. -/
theorem frameSteps_global :
    letI : Who := Who.main
    UBFreeOracleIndepAFnStepRetPlaced.FrameStepsW {} globalM :=
  frameSteps_setting globalM 0 (pure []) _
    (UBFreeOracleIndepAAuxGlobExamples.inSetting_global _ (libOk_zero globalM "todo"))

/-- Mutation: `atexit_handler.ll` (`__cxa_atexit`) is not `DeclsBuiltin`. -/
theorem not_declsBuiltin_ax : ¬ Equiv.Corr.DeclsBuiltin UBFreeVCNoHandlers.axM :=
  UBFreeVCNoHandlers.ax_not_builtin

/-- Mutation: so it is in no setting, at any start and oracle. -/
theorem not_inSetting_ax (f : FnId) (args : M (List Val)) (o : Orc) :
    ¬ InSetting UBFreeVCNoHandlers.axM f args o :=
  fun hC => not_declsBuiltin_ax (declsBuiltin_of_setting hC)

end Equiv.Whole.UBFreeOracleIndepAFnStepRetEnvExamples
