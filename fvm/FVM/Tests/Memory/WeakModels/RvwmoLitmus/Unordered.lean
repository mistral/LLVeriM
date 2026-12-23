import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# RVWMO on the rest of the litmus suite: unordered reads

`R+fence.w.w+fence.tso`, `RSW` and `PPOCA`: outcomes allowed because an order on a read does not
hold. Sources as in `FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
-/

open FVM.Concurrency.Check (verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Tests.Concurrency.Model

/-- `R+fence.w.w+fence.tso`: Sometimes (the total-store-order fence does not order a write before a
read) -/
def rTso : KThr :=
  [rinit 2, [.wr .plain 0 1, .fence (.fence false true false true), .wr .plain 1 1],
    [.wr .plain 1 2, .fence .tso, .rd .plain 0 0]]
example : verdict (annot rTso) .forbidden rv [(⟨1, 2⟩, ⟨2, 0⟩)] = some true := by decide +kernel

/-- `RSW`: Sometimes (two reads of `z` from one write: rule 2 does not apply) -/
def rsw : KThr := [rinitN 3 2, [.wr .plain 0 1, .fence frw, .wr .plain 1 1],
  [.rd .plain 1 1, .rd .plain 2 0, .rd .plain 2 0, .rd .plain 0 0]]
example : verdict (annot rsw (addr := [(⟨2, 0⟩, ⟨2, 1⟩), (⟨2, 2⟩, ⟨2, 3⟩)])) .forbidden rv [] =
    some true := by
  decide +kernel

/-- `PPOCA`: Sometimes (a control dependency orders the write, not the read that takes its value
from it) -/
def ppoca : KThr :=
  [rinitN 3 2, [.wr .plain 0 1, .fence (.fence false true false true), .wr .plain 1 1],
    [.rd .plain 1 1, .wr .plain 2 1, .rd .plain 2 1, .rd .plain 0 0]]
example : verdict (annot ppoca (addr := [(⟨2, 2⟩, ⟨2, 3⟩)])
    (ctrl := [(⟨2, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨2, 2⟩), (⟨2, 0⟩, ⟨2, 3⟩)])) .forbidden rv [] =
    some true := by
  decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
