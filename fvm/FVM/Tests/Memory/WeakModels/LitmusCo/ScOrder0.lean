import FVM.Tests.Memory.WeakModels.LitmusBase.ScOrder

/-!
# The litmus suite: the SC order, part 1 of 2

`scbPol` under SC. Sources, conventions and credits as in `FVM.Tests.Memory.WeakModels.LitmusCo`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## The SC order -/

-- `SB+sc` closed by message passing: `scbPol`, in
-- `FVM.Tests.Memory.WeakModels.LitmusBase.ScOrder`, with `scbPol_coh` and `scbPol_rc11`
example : ¬ Allowed .forbidden sc scbPol [] := forbidden (by decide +kernel)

end FVM.Tests.Memory.WeakModels
