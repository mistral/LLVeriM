import FVM.Tests.Memory.WeakModels.LitmusBase.ScOrder

/-!
# The litmus suite: the SC order, part 2 of 2

`scbPol` under RC11 with `rs20`. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusCo`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

-- `SB+sc` closed by message passing: `scbPol`, in
-- `FVM.Tests.Memory.WeakModels.LitmusBase.ScOrder`, with `scbPol_coh` and `scbPol_rc11`
example : ¬ Allowed .forbidden rc20 scbPol [] := forbidden (by decide +kernel)

end FVM.Tests.Memory.WeakModels
