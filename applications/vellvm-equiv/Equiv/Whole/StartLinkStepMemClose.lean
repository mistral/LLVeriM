import Equiv.Whole.StartLinkStepMemAlloca
import Equiv.Whole.StartLinkStoreArm
import Equiv.Whole.StartLinkStoreBodyProof
import Equiv.Whole.StartLinkReadOffZ
import Equiv.Whole.StartLinkMemLSClosed
import Equiv.Whole.StartLinkStepMemIntr
/-!
# `stepSim_stmt .mem` from the open premises only

In the pattern of
`StartLinkStepEnvClose`. This is `StartLinkStepMem.stepSim_mem_of_cases` with every proved piece
discharged inside:

* `MemCase QAlloca`: `StartLinkAllocaArm.memCase_alloca`.
* `MemCase QLoad`: `StartLinkMemLSClosed.memCase_load_closed` (`memCase_load_of` with
  `StartLinkLoadBody.loadBody`, `StartLinkAFL.accessFreeL` and
  `StartLinkReadOffZ.offZ_rdLoad`).
* `MemCase QStore`: `StartLinkMemLSClosed.memCase_store_closed` (`memCase_store_of` with
  `StartLinkStoreBodyProof.storeBody` and `StartLinkAFL.accessFreeL`).
* `MemCase QIntr`: `StartLinkStepMemIntr.memCase_intr_closed`.
* `FramesU` (`StartLinkFramesU.framesU_of_hyp`) and the `ExtraBound` statements are already
  discharged inside `stepSim_mem_of_cases`.

What `stepSim_mem` still takes:

* `RoomU` in its discharge form, under `Hyp` and start-link premise (h).

No statement is changed and no premise is added.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkStepMemClose

open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepMem

/-- **`stepSim_stmt .mem`**, with the proved pieces discharged and the open ones named. -/
theorem stepSim_mem
    (hR : ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
      RoomU m lm file f args o) :
    stepSim_stmt .mem :=
  stepSim_mem_of_cases StartLinkAllocaArm.memCase_alloca
    StartLinkMemLSClosed.memCase_load_closed StartLinkMemLSClosed.memCase_store_closed
    StartLinkStepMemIntr.memCase_intr_closed hR

end Equiv.Whole.StartLinkStepMemClose
