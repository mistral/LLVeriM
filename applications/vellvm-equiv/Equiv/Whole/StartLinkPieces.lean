import Equiv.Whole.StartLinkCompose
import Equiv.Whole.StartLinkStepEnvClose
import Equiv.Whole.StartLinkStepMemClose
import Equiv.Whole.StartLinkStepCtl
import Equiv.Whole.StartLinkStepCall
import Equiv.Whole.StartLinkStepRet
import Equiv.Whole.StartLinkReadOffZ
import Equiv.Whole.StartLinkAccessFreeL
import Equiv.Whole.StartLinkStepRetFn
import Equiv.Whole.StartLinkCallCode
import Equiv.Whole.PlainActsStmt
import Equiv.Whole.StartLinkRInitAFProof
import Equiv.Whole.StartLinkActPlainClose
import Equiv.Whole.StartLinkActsUClose
import Equiv.Whole.StartLinkCallBegin
import Equiv.Whole.StartLinkRoomUClose
import Equiv.Whole.StartLinkNoVaEnv
import Equiv.Whole.StartLinkCallClose

/-!
# The start link's final assembly under option (4)

**The proof of `StartLink.startLink_stmt` under option (4).** `pieces` builds
`StartLinkCompose.Pieces` from the class closers, and `startLink` chains it into
`StartLinkCompose.startLink_of_pieces`. Both take no argument: every piece is proved on the base, and
no statement is changed and no premise is added (each closer is used by name).

The class closers, each with its proved pieces discharged inside:

* `.env`: `StartLinkStepEnvClose.stepSim_env`; its `ActsReachU_stmt` is `PlainActs.actsReachU`, its
  `StartActPlain_stmt` is `StartLinkActPlain.startActPlain`, its `ReadOffZ RdCStr` is
  `StartLinkReadOffZ.offZ_rdCStr` and its `accessFreeL_stmt` is
  `StartLinkAFL.accessFreeL` (all proved).
* `.mem`: `StartLinkStepMemClose.stepSim_mem` (alloca, load, store, intr,
  FramesU, ExtraBound inside).
* `.ctl`: `StartLinkActsUClose.stepSim_ctl` (proved, `activeActsU`).
* `.call`: `StartLinkStepCall.stepSim_call`: A2 is
  `StartLinkCallInitFn.initFnArm`, A3 is
  `StartLinkCallBegin.beginCallArm_of StartLinkNoVa.startActNoVa` and A4a is
  `StartLinkCallCode.callCodeReach`.
* `.ret`: `StartLinkStepRet.stepSim_ret_of_fn StartLinkStepRetFn.retFnCase`
  (proved: the env-frame arm `stepSim_ret_env` is inside).
* R-init: `StartLinkRInitAF.rel_init` (proved).
* `RoomU` (`.mem`) and `MallocRoomU` (`.env`): `StartLinkRoomUClose.hRoom_closed` /
  `hMRoom_closed` (proved: the RoomU chain, every case, `StartLinkRoomUClosed`, with
  `PlainActs.accessFree4`).
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkPieces
set_option autoImplicit false

/-- **`Pieces`**, every field from its proved class closer. -/
theorem pieces : StartLinkCompose.Pieces where
  mem := StartLinkStepMemClose.stepSim_mem StartLinkRoomUClose.hRoom_closed
  ctl := StartLinkActsUClose.stepSim_ctl
  call := StartLinkStepCall.stepSim_call
  ret := StartLinkStepRet.stepSim_ret_of_fn StartLinkStepRetFn.retFnCase
  env := StartLinkStepEnvClose.stepSim_env PlainActs.actsReachU StartLinkActPlain.startActPlain
    StartLinkRoomUClose.hMRoom_closed StartLinkAFL.accessFreeL StartLinkReadOffZ.offZ_rdCStr
  relInit := StartLinkRInitAF.rel_init

/-- **The start-link headline** `StartLink.startLink_stmt` (StartLink.lean:189),
with no argument: `StartLinkCompose.startLink_of_pieces pieces`. -/
theorem startLink : StartLink.startLink_stmt :=
  StartLinkCompose.startLink_of_pieces pieces

end Equiv.Whole.StartLinkPieces
