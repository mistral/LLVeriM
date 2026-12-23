import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# RVWMO on the rest of the litmus suite: `RDW`

Sources as in `FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Tests.Concurrency.Model

/-- `RDW`: Never (two reads of `z` from different writes). Forbidden without rule 2: the first read
of `z` reads the initial value, so it reads before thread `3`'s write, which the second read reads
from another thread (`fr ; rfe`, both in the main axiom). -/
def rdw : KThr := [rinitN 3 3, [.wr .plain 0 1, .fence frw, .wr .plain 1 1],
  [.rd .plain 1 1, .rd .plain 2 0, .rd .plain 2 1, .rd .plain 0 0], [.wr .plain 2 1]]
example : verdict (annot rdw (addr := [(⟨2, 0⟩, ⟨2, 1⟩), (⟨2, 2⟩, ⟨2, 3⟩)])) .forbidden rv [] =
    some false := by
  decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
