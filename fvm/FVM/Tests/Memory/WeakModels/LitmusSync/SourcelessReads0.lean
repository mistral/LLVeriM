import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: sourceless reads, part 1 of 2

Reads of an uninitialised location and of a value no write writes, and `mpRA` with every read free
to have no source. Sources, conventions and credits as in `FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Sourceless reads -/

/-- A read of a location no thread writes (`x` is not initialised), of the value `5`. Under
`forbidden` it has no consistent graph; under `anyValue` it may read any value. -/
def uninit : Thr := [[.spawn 1], [.rd .rlx 0 5]]

example : ¬ Allowed .forbidden sc uninit [] := forbidden (by decide +kernel)
theorem uninit_coh : ¬ Allowed .forbidden coh uninit [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 uninit [] := forbid11OfCoh uninit_coh
example : Allowed .anyValue sc uninit [] := allowed (by decide +kernel)
theorem uninit_rc11 : Allowed .anyValue rc11 uninit [] := allowed (by decide +kernel)
example : Allowed .anyValue coh uninit [] := cohOf11 uninit_rc11
example : Allowed .anyValue cohLoc uninit [] := allowed (by decide +kernel)

/-- A read of an initialised location, of a value no write writes: sourceless, it would be
coherence-before the initial write that happens before it, so it is forbidden under both rules
(a read of an initialised location has a source; docs: graphs and models, "The initial
state"). -/
def initNoSrc : Thr := [[.wr .rel 0 0, .spawn 1], [.rd .rlx 0 7]]

example : ¬ Allowed .anyValue sc initNoSrc [] := forbidden (by decide +kernel)
theorem initNoSrc_coh : ¬ Allowed .anyValue coh initNoSrc [] := forbidden (by decide +kernel)
example : ¬ Allowed .anyValue rc11 initNoSrc [] := forbid11OfCoh initNoSrc_coh
example : ¬ Allowed .anyValue cohLoc initNoSrc [] := forbidden (by decide +kernel)

/-- With every location initialised, the rule for sourceless reads changes no verdict. -/
example : ¬ Allowed .anyValue coh mpRA [] := forbidden (by decide +kernel)

end FVM.Tests.Memory.WeakModels
