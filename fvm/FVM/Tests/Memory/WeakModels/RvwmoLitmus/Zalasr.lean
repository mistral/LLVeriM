import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# RVWMO on the rest of the litmus suite: release then acquire, as herd and as Zalasr

`SB+porlaqs` (each thread a store-release, then a load-acquire of the other location) and
`MP+porlrl+poaqaq`, with their annotated plain accesses read two ways. As herd7's `riscv.cat` reads
them (`acc`: release-consistent, not sequentially consistent), store buffering is allowed, the
recorded herd and Flat verdict. As the specification's Zalasr load-acquire and store-release
(`lasr`: always sequentially consistent), PPO rule 7 orders each store-release before the
load-acquire after it, and store buffering is forbidden. Message passing is forbidden both ways
(rules 5 and 6). Sources as in `FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Tests.Concurrency.Model

/-- `SB+porlaqs` as herd reads it: Sometimes (herd, Flat) -/
def sbRlAq : KThr := [rinit 2, [.wr (.acc false true) 0 1, .rd (.acc true false) 1 0],
  [.wr (.acc false true) 1 1, .rd (.acc true false) 0 0]]
example : verdict (annot sbRlAq) .forbidden rv [] = some true := by decide +kernel

/-- `SB+porlaqs` with Zalasr's load-acquire and store-release: forbidden by PPO rule 7 -/
def sbLasr : KThr := [rinit 2, [.wr (.lasr false true) 0 1, .rd (.lasr true false) 1 0],
  [.wr (.lasr false true) 1 1, .rd (.lasr true false) 0 0]]
example : verdict (annot sbLasr) .forbidden rv [] = some false := by decide +kernel

/-- `MP+porlrl+poaqaq` with Zalasr's load-acquire and store-release: forbidden, as with herd's
reading (`mpRlAq`) -/
def mpLasr : KThr := [rinit 2, [.wr (.lasr false true) 0 1, .wr (.lasr false true) 1 1],
  [.rd (.lasr true false) 1 1, .rd (.lasr true false) 0 0]]
example : verdict (annot mpLasr) .forbidden rv [] = some false := by decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
