import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: load buffering

`LB+rlx` and `LB+acq+rel`. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.Litmus`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Load buffering -/

/-- `LB+rlx`: `x = 1; y := 1 ‖ y = 1; x := 1`. Dat3M: sc FAIL, rc11 FAIL, c11 PASS,
rc11-cpp20 FAIL; SC per location admits it (`GLB_cohLoc`, in `FVM.Tests.Memory.WeakModels.Coh`). -/
def lbRlx : Thr := [init 2, [.rd .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 1, .wr .rlx 0 1]]

example : ¬ Allowed .forbidden sc lbRlx [] := forbidden (by decide +kernel)
theorem lbRlx_rc20 : ¬ Allowed .forbidden rc20 lbRlx [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 lbRlx [] := forbid11Of20 lbRlx_rc20
example : Allowed .forbidden coh lbRlx [] := allowed (by decide +kernel)
example : Allowed .forbidden cohLoc lbRlx [] := allowed (by decide +kernel)

/-- `LB+acq+rel`: acquire reads, release writes. Dat3M: sc, rc11, c11, rc11-cpp20 FAIL. -/
def lbRA : Thr := [init 2, [.rd .acq 0 1, .wr .rel 1 1], [.rd .acq 1 1, .wr .rel 0 1]]

theorem lbRA_coh : ¬ Allowed .forbidden coh lbRA [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 lbRA [] := forbid11OfCoh lbRA_coh

end FVM.Tests.Memory.WeakModels
