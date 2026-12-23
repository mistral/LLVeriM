import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: release sequences, part 1 of 2

`MP+relrs+acq`. Sources, conventions and credits as in `FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Release sequences (tests of the suite `research34`) -/

/-- `MP+relrs+acq`: `x := 1; y :=rel 1; y := 2 ‖ y =acq 2; x = 0`. The relaxed `y := 2` is in
the release sequence `rs11` of `y := 1` (same thread), not in `rs20`. Dat3M: rc11 FAIL,
rc11-cpp20 PASS. -/
def mpRelRS : Thr :=
  [init 2, [.wr .rlx 0 1, .wr .rel 1 1, .wr .rlx 1 2], [.rd .acq 1 2, .rd .rlx 0 0]]

example : ¬ Allowed .forbidden rc11 mpRelRS [] := forbidden (by decide +kernel)
example : Allowed .forbidden rc20 mpRelRS [] := allowed (by decide +kernel)

end FVM.Tests.Memory.WeakModels
