import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: verdicts on litmus shapes, part 1 of 3

`MP` and `SB`, without and with fences. Modes, threads and litmus shapes of
`FVM.Tests.Memory.WeakModels.RvwmoSupport`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model

example : verdict (annot mp) .forbidden rv [] = some true := by decide +kernel
example : verdict (annot mpF) .forbidden rv [] = some false := by decide +kernel
example : verdict (annot sb) .forbidden rv [] = some true := by decide +kernel
example : verdict (annot sbF) .forbidden rv [] = some false := by decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
