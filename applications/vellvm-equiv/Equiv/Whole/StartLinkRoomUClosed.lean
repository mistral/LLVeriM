import Equiv.Whole.StartLinkRoomUFinal
import Equiv.Whole.StartLinkRoomUEntry
import Equiv.Whole.StartLinkRoomUChainStartAll
import Equiv.Whole.StartLinkRoomUCase2
import Equiv.Whole.StartLinkRoomUTerm
import Equiv.Whole.StartLinkRoomUCase4
import Equiv.Whole.StartLinkRoomUResumeAsm
import Equiv.Whole.StartLinkRoomUCase6Final
import Equiv.Whole.StartLinkRoomUChainCover
import Equiv.Whole.StartLinkMallocExtractClose

/-!
# `RoomU` and `MallocRoomU` with every case proved

`StartLinkRoomUFinal`'s wiring (`roomU_of_parts`, `mallocRoomU_of_parts`) at the proved case
Props: `entryExists4`, `chainStart4`, `chainStep2Plain4`/`chainStep2Intr4`,
`chainStep3_4`, `chainStep4_4`, `chainStep5_4`, `chainStep6_4`, `chainCover4`,
`extractAlloca4` and `extractMalloc4` (with `sysNone_of_reachL`).

The one hypothesis left is `AccessFree4`, the `PlainActs.AccessFree4_stmt` text, which is proved as
`PlainActs.accessFree4`. The final close instantiates it. No new premise: the conclusions keep
`RoomU`'s and `MallocRoomU`'s own premises `Hyp` and `ArgcFileOk`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

/-- **`RoomU`, every chain case proved**; only `AccessFree4` remains (proved on memren-addrfree). -/
theorem roomU_of_accessFree (hAF : AccessFree4)
    (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o)
    (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepMem.RoomU m lm file f args o :=
  roomU_of_parts StartLinkRoomUEntry.entryExists4 chainStart4 chainStep2Plain4 chainStep2Intr4
    StartLinkRoomUTerm.chainStep3_4 StartLinkRoomUCase4.chainStep4_4 chainStep5_4
    StartLinkRoomUCase6.chainStep6_4 chainCover4 hAF extractAlloca4 p m lm file f args o hH hA

/-- **`MallocRoomU`, every chain case proved**; only `AccessFree4` remains. -/
theorem mallocRoomU_of_accessFree (hAF : AccessFree4)
    (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o)
    (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepEnvMalloc.MallocRoomU m lm file f args o :=
  mallocRoomU_of_parts StartLinkRoomUEntry.entryExists4 chainStart4 chainStep2Plain4
    chainStep2Intr4 StartLinkRoomUTerm.chainStep3_4 StartLinkRoomUCase4.chainStep4_4 chainStep5_4
    StartLinkRoomUCase6.chainStep6_4 chainCover4 hAF StartLinkMallocExtractClose.extractMalloc4
    p m lm file f args o hH hA

end Equiv.Whole.StartLinkRoomUChain
