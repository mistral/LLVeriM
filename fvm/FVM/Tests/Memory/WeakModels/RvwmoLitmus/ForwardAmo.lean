import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# RVWMO on the rest of the litmus suite: `ForwardAMO`

Sources as in `FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Tests.Concurrency.Model

/-- `ForwardAMO`: Never (rule 3 on an update, rule 6, a control dependency) -/
def fwdAmo : KThr := [rinitN 3 2, [.rd .plain 0 1, .fence frw, .wr .plain 1 1],
  [.rd .plain 1 1, .upd (.amo false true) 2 0 1, .rd .plain 2 1, .wr .plain 0 1]]
example : verdict (annot fwdAmo (ctrl := [(⟨2, 2⟩, ⟨2, 3⟩)])) .forbidden rv [] = some false := by
  decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
