import FVM.Tests.Memory.WeakModels.LitmusBase.Iriw

/-!
# The litmus suite: IRIW, part 2 of 2

`IRIW+fences-sc` (`iriwF`) under SC and RC11 with `rs20`. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusCo`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

-- `IRIW+fences-sc`: `iriwF`, in `FVM.Tests.Memory.WeakModels.LitmusBase.Iriw`, with `iriwF_coh` and
-- `iriwF_rc11`
example : ¬ Allowed .forbidden sc iriwF [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc20 iriwF [] := forbidden (by decide +kernel)

end FVM.Tests.Memory.WeakModels
