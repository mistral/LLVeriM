import Equiv.Whole.StartLinkActPlain
import Equiv.Whole.StartLinkActPlainStart
import Equiv.Whole.StartLinkActPlainEnv
import Equiv.Whole.StartLinkActPlainResume

/-!
# `StartActPlain_stmt`, closed

`startActPlain_of` (the `NFInv` walk and the `PF` walk)
applied to the six named pieces, each proved in its own file:

* `SetupNF_stmt`, `StartFnNF_stmt`, `InitNF_stmt`: `StartLinkActPlainStart`.
* `EnvNF_stmt`: `StartLinkActPlainEnv`.
* `FnResumeNF_stmt`, `EnvResumeNF_stmt`: `StartLinkActPlainResume`.

No premise beyond `StartActPlain_stmt`'s own binders.
-/

namespace Equiv.Whole.StartLinkActPlain
set_option autoImplicit false

/-- **`StartActPlain_stmt`, proved.** -/
theorem startActPlain : StartLinkStepEnvKit.StartActPlain_stmt :=
  startActPlain_of StartLinkActPlainStart.setupNF_stmt StartLinkActPlainStart.startFnNF_stmt
    StartLinkActPlainStart.initNF_stmt StartLinkActPlainEnv.envNF fnResumeNF envResumeNF

end Equiv.Whole.StartLinkActPlain
