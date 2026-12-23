import Equiv.Whole.StartLinkStepEnvPuts
import Equiv.Whole.StartLinkStepEnvMallocArm
import Equiv.Whole.StartLinkAttrsReach
import Equiv.Whole.StartLinkExtraReach
import Equiv.Whole.StartLinkByteReadReach
import Equiv.Whole.StartLinkStepEnvFree

/-!
# `stepSim_stmt .env` from the open premises only

`stepSim_env_of_cases` (`StartLinkStepEnv`) with every proved piece discharged inside:
`FreeOff0U_stmt` (`StartLinkFreeOff0.freeOff0U`), the `ExtraBound` statements
(`StartLinkRel.ExtraReach.extraBound_init`/`extraBound_step`), `AttrsReachU_stmt`
(`StartLinkAttrsReach.attrsReachU`), `byteReadReach_stmt RdCStr` modulo `ReadOffZ RdCStr`
(`StartLinkByteReadReach.byteReadReach_rdCStr`), and the arms `envCase_exit`/`noDecl`/`started`,
`envCase_putchar`, `envCase_malloc`, `envCase_puts`, `envCase_free` (`TopNPReachU_stmt` is
`StartLinkByteReadReach.topNPReachU` inside the puts and free arms).

What `stepSim_env` still takes (each a named statement owned elsewhere): `ActsReachU_stmt`,
`StartActPlain_stmt`, `MallocRoomU` (At form), the linked fast path `accessFreeL_stmt` and
`ReadOffZ RdCStr`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkStepEnvClose

open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvKit

/-- **`stepSim_stmt .env`**, with the proved pieces discharged and the open ones named. -/
theorem stepSim_env (hAc : ActsReachU_stmt) (hSP : StartActPlain_stmt)
    (hRoom : ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
      StartLinkStepEnvMalloc.MallocRoomU m lm file f args o)
    (hAF : StartLinkStepMem.accessFreeL_stmt)
    (hz : StartLinkByteReadReach.ReadOffZ StartLinkRen.RdCStr) :
    stepSim_stmt .env :=
  stepSim_env_of_cases ExtraReach.extraBound_init ExtraReach.extraBound_step
    StartLinkFreeOff0.freeOff0U
    StartLinkStepEnvArms.envCase_exit StartLinkStepEnvArms.envCase_noDecl
    StartLinkStepEnvArms.envCase_started
    (StartLinkStepEnvMalloc.envCase_malloc hAc StartLinkAttrsReach.attrsReachU hSP hRoom)
    (StartLinkStepEnvFree.envCase_free hAc StartLinkAttrsReach.attrsReachU hSP)
    (StartLinkStepEnvPuts.envCase_puts hAc StartLinkAttrsReach.attrsReachU hSP hAF
      (StartLinkByteReadReach.byteReadReach_rdCStr hz))
    (StartLinkStepEnvPutchar.envCase_putchar hAc StartLinkAttrsReach.attrsReachU hSP)

end Equiv.Whole.StartLinkStepEnvClose
