import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: write-to-read causality

`WRC+rlx` and `WRC+rel+acq`. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusCo`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Write-to-read causality -/

/-- `WRC+rlx`: `x := 1 ‖ x = 1; y := 1 ‖ y = 1; x = 0`, all relaxed. Dat3M: sc FAIL, rc11
PASS, c11 PASS, rc11-cpp20 PASS. -/
def wrcRlx : Thr :=
  [init 3, [.wr .rlx 0 1], [.rd .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 1, .rd .rlx 0 0]]

example : ¬ Allowed .forbidden sc wrcRlx [] := forbidden (by decide +kernel)
theorem wrcRlx_rc11 : Allowed .forbidden rc11 wrcRlx [] := allowed (by decide +kernel)
example : Allowed .forbidden rc20 wrcRlx [] := rc20Of11 wrcRlx_rc11
example : Allowed .forbidden coh wrcRlx [] := cohOf11 wrcRlx_rc11

/-- `WRC+rel+acq`: happens-before is transitive. Dat3M: sc, rc11, c11, rc11-cpp20 FAIL. -/
def wrcRA : Thr :=
  [init 3, [.wr .rel 0 1], [.rd .acq 0 1, .wr .rel 1 1], [.rd .acq 1 1, .rd .rlx 0 0]]

theorem wrcRA_coh : ¬ Allowed .forbidden coh wrcRA [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc20 wrcRA [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 wrcRA [] := forbid11OfCoh wrcRA_coh

end FVM.Tests.Memory.WeakModels
