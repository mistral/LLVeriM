import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: message passing, part 1 of 2

`MP+rlx+rlx` and `MP+rel+acq`. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.Litmus`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Message passing -/

/-- `MP+rlx+rlx`: `x := 1; y := 1 ‖ y = 1; x = 0`, all relaxed. Dat3M: sc FAIL, rc11 PASS,
c11 PASS, rc11-cpp20 PASS. -/
def mpRlx : Thr := [init 2, [.wr .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 1, .rd .rlx 0 0]]

example : ¬ Allowed .forbidden sc mpRlx [] := forbidden (by decide +kernel)
theorem mpRlx_rc11 : Allowed .forbidden rc11 mpRlx [] := allowed (by decide +kernel)
example : Allowed .forbidden rc20 mpRlx [] := rc20Of11 mpRlx_rc11
example : Allowed .forbidden coh mpRlx [] := cohOf11 mpRlx_rc11

-- `MP+rel+acq`: `mpRA`, in `FVM.Tests.Memory.WeakModels.Support`
example : ¬ Allowed .forbidden sc mpRA [] := forbidden (by decide +kernel)
theorem mpRA_coh : ¬ Allowed .forbidden coh mpRA [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc20 mpRA [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 mpRA [] := forbid11OfCoh mpRA_coh

end FVM.Tests.Memory.WeakModels
