import Equiv.Whole.StartLinkMallocRoomUExtract
import Equiv.Whole.StartLinkMallocSysNone

/-!
# ExtractMalloc4

`ExtractMalloc4` (StartLinkRoomUChain) follows from
`extractMalloc4_of_sysNone` and the reach fact
`sysNone_of_reachL : SysNoneMalloc`. `SysNoneMalloc` is a property of the FVM semantics
(only `Libc.Res.next` sets `EnvFrame.sys`, and that step also sets `started`), not a premise of
any statement, so no new hypothesis is needed.
Axioms: the standard three.
-/

namespace Equiv.Whole.StartLinkMallocExtractClose

open Equiv.Whole.StartLinkRoomUChain

theorem extractMalloc4 : ExtractMalloc4 :=
  StartLinkMallocRoomUExtract.extractMalloc4_of_sysNone StartLinkMallocSysNone.sysNone_of_reachL

end Equiv.Whole.StartLinkMallocExtractClose
