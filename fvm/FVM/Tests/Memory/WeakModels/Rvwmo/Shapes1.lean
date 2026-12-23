import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: verdicts on litmus shapes, part 2 of 3

`LB`, without and with dependencies. Modes, threads and litmus shapes of
`FVM.Tests.Memory.WeakModels.RvwmoSupport`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model

example : verdict (annot lb) .forbidden rv [] = some true := by decide +kernel
example : verdict (annot lb (data := lbD)) .forbidden rv [] = some false := by decide +kernel
example : verdict (annot lb (ctrl := lbD)) .forbidden rv [] = some false := by decide +kernel
example : verdict (annot lb (addr := lbD)) .forbidden rv [] = some false := by decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
