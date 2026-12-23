import FVM.Tests.Memory.Binding.CohRC11.B1Enum.None
import FVM.Tests.Memory.Binding.CohRC11.B1Enum.Init
import FVM.Tests.Memory.Binding.CohRC11.B1Enum.Rel
import FVM.Tests.Memory.Binding.CohRC11.B1Enum.Pin
import FVM.Tests.Memory.Binding.CohRC11.B1Enum.Plain
import FVM.Tests.Memory.Binding.CohRC11.B1Enum.Self

/-! Part of `FVM.Tests.Memory.Binding.CohRC11`: CE-B1, RC11 rejects every revaluation at the keys of
`FVM.Tests.Memory.Binding.CohRC11.B1`,
from its parts, one per source of `u_x` (`B1Enum.None`, …, `B1Enum.Self`). -/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-- **Per event, RC11 rejects every revaluation at the keys `kx = ky = true`**: every source of
each racing update (none, the initial store, the release store, the pin, the plain store,
itself). -/
theorem b1_rcJ (sx sy : Src) :
    ¬ rcJ.cons .anyValue (mkG (b1Thr sx sy) (b1Rf sx sy) (b1Co true true)) := by
  cases sx
  · exact b1_rcJ_none sy
  · exact b1_rcJ_init sy
  · exact b1_rcJ_rel sy
  · exact b1_rcJ_pin sy
  · exact b1_rcJ_plain sy
  · exact b1_rcJ_self sy

/-- **Per access, the same.** -/
theorem b1_rcA1 (sx sy : Src) :
    ¬ rcA1.cons .anyValue (mkG (liftThr 0 (b1Thr sx sy)) (b1Rf sx sy) (b1Co true true)) := by
  cases sx
  · exact b1_rcA1_none sy
  · exact b1_rcA1_init sy
  · exact b1_rcA1_rel sy
  · exact b1_rcA1_pin sy
  · exact b1_rcA1_plain sy
  · exact b1_rcA1_self sy

end FVM.Tests.Memory.Binding.CohRC11
