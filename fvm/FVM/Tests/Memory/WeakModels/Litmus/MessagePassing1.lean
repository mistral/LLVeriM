import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: message passing, part 2 of 2

`MP+fences`. Sources, conventions and credits as in `FVM.Tests.Memory.WeakModels.Litmus`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-- `MP+fences`: relaxed accesses, a release fence and an acquire fence. Dat3M: sc, rc11, c11,
rc11-cpp20 FAIL. -/
def mpF : Thr :=
  [init 2, [.wr .rlx 0 1, .fence .rel, .wr .rlx 1 1], [.rd .rlx 1 1, .fence .acq, .rd .rlx 0 0]]

example : ¬ Allowed .forbidden sc mpF [] := forbidden (by decide +kernel)
theorem mpF_coh : ¬ Allowed .forbidden coh mpF [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc20 mpF [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 mpF [] := forbid11OfCoh mpF_coh

end FVM.Tests.Memory.WeakModels
