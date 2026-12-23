import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# RVWMO on the rest of the litmus suite: `ForwardSc`

Sources as in `FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Tests.Concurrency.Model

/-- `ForwardSc`: Never (rule 3 on an exclusive write) -/
def fwdSc : KThr := [rinitN 3 2, [.rd .plain 0 1, .fence frw, .wr .plain 1 1],
  [.rd .plain 1 1, .rd lr0 2 0, .wr (.sc false true) 2 1, .rd .plain 2 1, .wr .plain 0 1]]
example : verdict (annot fwdSc (ctrl := [(⟨2, 3⟩, ⟨2, 4⟩)]) (rmw := [(⟨2, 1⟩, ⟨2, 2⟩)])) .forbidden
    rv [] = some false := by
  decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
