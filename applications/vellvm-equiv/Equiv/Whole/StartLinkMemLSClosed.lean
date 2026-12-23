import Equiv.Whole.StartLinkStoreArm
import Equiv.Whole.StartLinkStoreBodyProof
import Equiv.Whole.StartLinkReadOffZ
import Equiv.Whole.StartLinkAccessFreeL

/-!
# `MemCase QLoad` and `MemCase QStore`, closed

The load and store arms with every input plugged in, each a proved theorem:

* `memCase_load_closed : MemCase QLoad` is `StartLinkLoadArm.memCase_load_of` at
  `StartLinkLoadBody.loadBody`, `StartLinkAFL.accessFreeL` and
  `StartLinkReadOffZ.offZ_rdLoad`. `byteReadReach_stmt RdLoad` and
  `TopNPReachU_stmt` are discharged inside `memCase_load_of`.
* `memCase_store_closed : MemCase QStore` is `StartLinkStoreArm.memCase_store_of` at
  `StartLinkStoreBodyProof.storeBody` and `StartLinkAFL.accessFreeL`. S1 is discharged
  inside it by `StartLinkStoreReach.wrStore_notDead`.

The `.mem` closer (`StartLinkStepMemClose.stepSim_mem`) plugs both into
`StartLinkStepMem.stepSim_mem_of_cases`.

Nothing is assumed and no statement changes. Axioms: std-3.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkMemLSClosed

open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepMem

/-- **`MemCase QLoad`, proved.** -/
theorem memCase_load_closed : MemCase QLoad :=
  StartLinkLoadArm.memCase_load_of StartLinkLoadBody.loadBody StartLinkAFL.accessFreeL
    StartLinkReadOffZ.offZ_rdLoad

/-- **`MemCase QStore`, proved.** -/
theorem memCase_store_closed : MemCase QStore :=
  StartLinkStoreArm.memCase_store_of StartLinkStoreBodyProof.storeBody StartLinkAFL.accessFreeL

end Equiv.Whole.StartLinkMemLSClosed
