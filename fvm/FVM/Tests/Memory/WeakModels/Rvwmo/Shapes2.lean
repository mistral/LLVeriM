import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: verdicts on litmus shapes, part 3 of 3

`2+2W`, `CoRR`, updates and split read-modify-writes. Modes, threads and litmus shapes of
`FVM.Tests.Memory.WeakModels.RvwmoSupport`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model

example : verdict (annot w22) .forbidden rv w22co = some true := by decide +kernel
example : verdict (annot w22F) .forbidden rv w22co = some false := by decide +kernel
example : verdict (annot corr) .forbidden rv [] = some false := by decide +kernel
example : verdict (annot amo2) .forbidden rv [] = some false := by decide +kernel
example : verdict (annot lrsc2 (rmw := lrscD)) .forbidden rv [] = some false := by decide +kernel
example : verdict (annot mpRelAcq) .forbidden rv [] = some false := by decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
