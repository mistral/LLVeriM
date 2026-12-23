import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: store buffering

`SB+rlx`, `SB+sc` and `SB+fences-sc`. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.Litmus`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Store buffering -/

-- `SB+rlx`: `sbRlx`, in `FVM.Tests.Memory.WeakModels.Support`
example : ¬ Allowed .forbidden sc sbRlx [] := forbidden (by decide +kernel)
theorem sbRlx_rc11 : Allowed .forbidden rc11 sbRlx [] := allowed (by decide +kernel)
example : Allowed .forbidden rc20 sbRlx [] := rc20Of11 sbRlx_rc11
example : Allowed .forbidden coh sbRlx [] := cohOf11 sbRlx_rc11

/-- `SB+sc`: all accesses sequentially consistent. Dat3M: sc, rc11, c11, rc11-cpp20 FAIL. -/
def sbSC : Thr := [init 2, [.wr .sc 0 1, .rd .sc 1 0], [.wr .sc 1 1, .rd .sc 0 0]]

example : ¬ Allowed .forbidden sc sbSC [] := forbidden (by decide +kernel)
theorem sbSC_coh : ¬ Allowed .forbidden coh sbSC [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc20 sbSC [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 sbSC [] := forbid11OfCoh sbSC_coh

/-- `SB+fences-sc`: relaxed accesses separated by SC fences. Dat3M: sc, rc11, c11, rc11-cpp20
FAIL. -/
def sbF : Thr :=
  [init 2, [.wr .rlx 0 1, .fence .sc, .rd .rlx 1 0], [.wr .rlx 1 1, .fence .sc, .rd .rlx 0 0]]

theorem sbF_coh : ¬ Allowed .forbidden coh sbF [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 sbF [] := forbid11OfCoh sbF_coh

end FVM.Tests.Memory.WeakModels
