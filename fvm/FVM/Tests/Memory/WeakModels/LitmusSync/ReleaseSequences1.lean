import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: release sequences, part 2 of 2

`MP+rel+rmw+acq`. Sources, conventions and credits as in `FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-- `MP+rel+rmw+acq`: the release sequence of `y := 1` continues through another thread's update
`y: 1 → 2` under both sequences. Dat3M: rc11 FAIL, rc11-cpp20 FAIL. -/
def mpRelRmw : Thr :=
  [init 3, [.wr .rlx 0 1, .wr .rel 1 1], [.upd .rlx 1 1 2], [.rd .acq 1 2, .rd .rlx 0 0]]

theorem mpRelRmw_rc20 : ¬ Allowed .forbidden rc20 mpRelRmw [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 mpRelRmw [] := forbid11Of20 mpRelRmw_rc20

end FVM.Tests.Memory.WeakModels
