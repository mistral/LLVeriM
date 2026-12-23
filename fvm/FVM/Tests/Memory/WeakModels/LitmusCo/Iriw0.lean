import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: IRIW, part 1 of 2

`IRIW+rlx` and `IRIW+sc`. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusCo`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## IRIW -/

/-- `IRIW+rlx`: two writers, two readers that disagree on the order of the writes. Dat3M: sc
FAIL, rc11 PASS, c11 PASS, rc11-cpp20 PASS. -/
def iriwRlx : Thr :=
  [init 4, [.wr .rlx 0 1], [.wr .rlx 1 1], [.rd .rlx 0 1, .rd .rlx 1 0],
    [.rd .rlx 1 1, .rd .rlx 0 0]]

example : ¬ Allowed .forbidden sc iriwRlx [] := forbidden (by decide +kernel)
theorem iriwRlx_rc11 : Allowed .forbidden rc11 iriwRlx [] := allowed (by decide +kernel)
example : Allowed .forbidden rc20 iriwRlx [] := rc20Of11 iriwRlx_rc11
example : Allowed .forbidden coh iriwRlx [] := cohOf11 iriwRlx_rc11

/-- `IRIW+sc`: all accesses sequentially consistent. Dat3M: sc, rc11, c11, rc11-cpp20 FAIL. -/
def iriwSC : Thr :=
  [init 4, [.wr .sc 0 1], [.wr .sc 1 1], [.rd .sc 0 1, .rd .sc 1 0], [.rd .sc 1 1, .rd .sc 0 0]]

theorem iriwSC_coh : ¬ Allowed .forbidden coh iriwSC [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 iriwSC [] := forbid11OfCoh iriwSC_coh

end FVM.Tests.Memory.WeakModels
